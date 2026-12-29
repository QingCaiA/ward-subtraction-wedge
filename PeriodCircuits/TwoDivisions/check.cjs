// Finite cross-checks. No result of this script is imported into Lean.
'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path');
const digest=bytes=>require('node:crypto').createHash('sha256').update(bytes).digest('hex');
const mod=(a,b)=>((a%b)+b)%b;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function info(a,b,c){
  const x=b-2*a,W=c-b,r=(b-a)%W,k=(b-a-r)/W,h=Math.floor(W/r),s=W%r,H=a+c,g=gcd(gcd(a,b),c);
  assert(a>0 && x>0 && W>2*x && k>=2 && r>x && r<W);
  const inside=h>=2 && s<=x && r>=2*x+s;
  const pool=W-r+Math.min(r-x,2*Math.max(0,r-2*x));
  const p=r===2*x ? 2*x : (h===2 && r===2*x+s ? W : H);
  const q=s ? (h*k+2*k+1)*H+a+2*r-x : (h*k-1)*H+c+W;
  const Q=q+(s && r>3*x ? 2*a:a);
  return {a,b,c,x,W,r,k,h,s,H,g,inside,p,q,Q,pool};
}
function primitive(word){
  const pi=new Int32Array(word.length);
  for(let i=1,j=0;i<word.length;i++){
    while(j && word[j]!==word[i])j=pi[j-1];
    if(word[j]===word[i])j++;
    pi[i]=j;
  }
  const p=word.length-pi[word.length-1];
  return word.length%p===0?p:word.length;
}
function play(a,b,c,N){
  const G=new Uint8Array(N),O=new Uint8Array(N);
  for(let i=0;i<N;i++){
    const m=(i>=a?1<<G[i-a]:0)|(i>=b?1<<G[i-b]:0)|(i>=c?1<<G[i-c]:0);
    G[i]=(m&1)===0?0:(m&2)===0?1:(m&4)===0?2:3;
    O[i]=+(G[i]===0);
  }
  return {G,O};
}
function certify(data,more=false){
  const {a,b,c,p,q,Q,H}=data;
  const N=Q+p+c+1+(more?3*H:0),{G,O}=play(a,b,c,N);
  for(const [word,s] of [[G,Q],[O,q]]){
    let n=N-1-p;
    while(n>=0 && word[n]===word[n+p])n--;
    assert(n+1===s && N-(n+1)-p>=c);
    assert(primitive(word.subarray(s,s+p))===p);
  }
  return {G,O,N};
}
// Generate the predicted rows directly from the interval endpoints (including row zero).
function compare(data,G,O){
  const {a,b,c,p,q,Q,x,W,r,k,h,s,H}=data;
  const z=r-x,T=h*k,E=T+2*k+2;
  let count=0;
  for(let j=0;j*H+H<=O.length;j++){
    const M=j*H;
    function cell(l,i){
      const m=j+l,d=Math.floor(i/r)+1;
      const D=(i%r>=z && d*k<=m)||(i>=z-s && i<z && m>=T+k+1);
      const U=D||(r+z-s<=i && i<r+z && m>=E);
      return [+(!U),+(U && !(r-s<=i && i<r && m>=T+k+2)),+D];
    }
    for(let u=0;u<a;u++){
      const [L,B,D]=cell(Math.floor(u/W),u%W);
      assert(O[M+u]===L && O[M+a+u]===B && O[M+c+u]===D);
    }
    for(let i=0;i<W+x;i++){
      const v=(i<x && (i<x-s || j<T+2))||(i>=r && i%r<x && Math.floor(i/r)*k<=j)||
        (i>=r-s && i<r && j>=T+k+2);
      assert(O[M+2*a+i]===+v);
    }
    count+=H;
  }
  for(let t=q+a;t<G.length;t++){
    if(!O[t] && !O[t-a])assert(G[t]===(O[t-2*a]?2:3));
  }
  return count;
}
function contacts(data,O){
  const {a,b,c,q,H}=data,S=H;
  const o=i=>O[q+mod(i-q,S)],R=[],T=[];
  for(let i=0;i<S;i++){
    if(o(i)&&!o(i+a+b))R.push(i);
    if(o(i+a)&&!o(i+b))T.push(i);
  }
  const plus=new Map(),minus=new Map();
  const add=(m,i,t)=>{if(!m.has(i))m.set(i,[]);m.get(i).push(t)};
  for(const r of R)for(const t of T){add(plus,mod(r-t,S),r);add(minus,mod(t-r,S),t)}
  const L=Math.min(...plus.keys(),...minus.keys());
  return {L,plus:plus.get(L)||[],minus:minus.get(L)||[],R,T};
}
// Exact reverse reachability from both residues of an eventual closed pair, with all tail cycles.
function origins(data,O,L,t){
  const {a,b,c,q,H}=data,ds=[a,b,c],low=q+L;
  const J=n=>n>=0 && O[n]!== (n<L?0:O[n-L]);
  const norm=n=>n<low?n:low+mod(n-low,H);
  const pred=Array.from({length:low+H},()=>[]);
  for(let i=0;i<low+H;i++)if(J(i))for(const d of ds)if(J(i+d))pred[norm(i+d)].push(i);
  const queue=[low+mod(t-low,H),low+mod(t+a-low,H)],seen=new Set(queue);
  for(const n of queue)for(const i of pred[n])if(!seen.has(i)){seen.add(i);queue.push(i)}
  return [...seen].filter(i=>i<L).sort((a,b)=>a-b);
}
function endpoint(data,O,L,start){
  const {a,b,c,q}=data,seen=new Set([start]);
  for(const t of seen){
    assert(t<q+L);
    for(const d of [a,b,c])if(O[t+d]!==O[t+d-L])seen.add(t+d);
  }
  return {start,count:seen.size,last:Math.max(...seen),vertices:[...seen].sort((i,j)=>i-j)};
}
function controls(){
  const samples=[];
  for(const moves of [[236,473,486],[18,37,44],[14,29,35],[13,28,34],[42,91,111],[105,211,220]]){
    const d=info(...moves);
    if(!d.inside){
      const {G,O}=play(...moves,40000);
      const onset=Z=>{let i=Z.length-1-d.H;while(i>=0 && Z[i]===Z[i+d.H])i--;return i+1};
      d.p=d.H;d.q=onset(O);d.Q=onset(G);assert(d.Q<30000);
    }
    const {G,O}=certify(d,true);
    if(d.inside) compare(d,G,O);
    const c=contacts(d,O),{a,b,H,p,q,Q}=d;
    const roots=[...c.plus,...c.minus].map(t=>[t,origins(d,O,c.L,t)]);
    const witness=H%2?null:O.findIndex((z,i)=>i>=q && i<q+H && z!==O[i+H/2]);
    if(a===236)assert.deepEqual([p,q,Q,O[79427],O[79788]],[722,78939,79175,1,0]);
    if(a===18)assert.deepEqual([p,q,Q,c.L,c.plus.length,c.minus.length],[62,479,497,5,0,1]);
    if(a===14)assert.deepEqual([c.L,c.plus,c.minus,roots],[3,[1],[],[[1,[1]]]]);
    if(a===13)assert.deepEqual([c.L,c.plus.length,c.minus.length],[3,1,1]);
    const endpoints=a===14?[endpoint(d,O,3,0),endpoint(d,O,3,2)]:undefined;
    if(endpoints)assert.deepEqual(endpoints.map(t=>t.last),[190,187]);
    samples.push({moves,p,q,Q,endpoints,inside:d.inside,pool:d.pool,L:c.L,plus:c.plus,minus:c.minus,roots,
      halfMismatch:witness===null?null:[witness,witness+H/2,O[witness],O[witness+H/2]],
      onsetEdges:[O[q-1],O[q-1+p],G[Q-1],G[Q-1+p]],red:c.R,blueCount:c.T.length});
  }
  const Z=[...'1010010102101010210101101010210'].map(Number),L=Z.map(z=>+(z===0));
  assert(Z[0]!==0 && primitive(Z)===31 && primitive(L)===31);
  for(let i=0;i<31;i++){
    const p=new Set([18,37,44].map(d=>Z[mod(i-d,31)]));
    assert.equal([0,1,2,3].find(k=>!p.has(k)),Z[i]);
    assert.equal(L[i],+![18,37,44].some(d=>L[(i+d)%31]));
  }
  const c=contacts({a:18,b:37,c:44,H:62,q:0},L.concat(L));
  assert.deepEqual([c.L,c.plus.length,c.minus.length],[7,2,0]);
  return {samples,cyclic:{word:Z.join(''),moves:[18,37,44],least:31,validStart:false,...c}};
}
function edges(){
  const stat={games:0,heaps:0,rowSites:0,nonPrimitiveInputs:0,H:0,AH:0,AHB:0,delay2a:0};
  for(const x of [1,2,3,4,7]) for(let s=0;s<=x;s++) for(const gap of [0,1,2,3,4,7,11])
  for(const h of [2,3,4,6,9])for(const k of [2,3,4,7,12]){
    const r=2*x+s+gap,W=h*r+s,a=k*W+r-x,b=2*a+x,c=b+W;
    const d=info(a,b,c);assert(d.inside);
    const {G,O,N}=certify(d,true);
    stat.games++;stat.heaps+=N;stat.rowSites+=compare(d,G,O);
    if(d.g>1)stat.nonPrimitiveInputs++;
    if(d.Q-d.q===2*d.a)stat.delay2a++;
    stat['AHB'.split('').filter((_,i)=>[a+b,a+c,b+c][i]%d.p===0).join('')]++;
  }
  return stat;
}
function baseline(dir){
  const hashes={old:'7e9d944281688c3c8f1c4ae90f0c9b9568b312749b12e767a482b59b843f7ab8',
    new:'9c3edcc184c6aaba84337556660fe55e20f02a3f0ecae8d6192eacfb920217a8',
    stress:'347b7e56bcc2b9ea10dd034155bde44e8c90864752a414820fe2d6bb39d98e20'};
  const out={};
  for(const [name,hash] of Object.entries(hashes)){
    const buf=fs.readFileSync(path.join(dir,name+'.csv'));assert.equal(digest(buf),hash);
    const lines=buf.toString('utf8').trimEnd().split(/\r?\n/);assert(lines.shift().endsWith('finalPrime'));
    const stat={sha256:hash,total:lines.length,area:0,heaps:0,H:0,AH:0,AHB:0,evenH:0,only2:0,only2AfterL:0,with2:0,
      candidates:0,afterSupply:0,afterBoth:0,withDistance:0,afterSupplyWithDistance:0,afterBothWithDistance:0};
    for(const line of lines){
      const v=line.split(',');assert.equal(v.length,16);
      const d=info(+v[0],+v[1],+v[2]),hits=v[5],L=+v[6],tr=+v[9];
      if(d.inside){
        assert.equal(d.p,+v[3]);assert.equal(d.q,+v[4]);
        const {N}=certify(d);stat.heaps+=N;stat.area++;stat[hits]++;
        if(hits==='H' && d.H%2===0)stat.evenH++;
      }
      if(hits!=='H'||tr)continue;
      const P=v[15].split(' ').filter(Boolean).map(Number),R=P.filter(j=>L>d.a||j*d.g<=L);
      if(P.length)stat.candidates++;
      if(R.length)stat.withDistance++;
      if(P.some(j=>2*j*d.g<=d.pool)){stat.afterSupply++;if(!d.inside)stat.afterBoth++}
      if(R.some(j=>2*j*d.g<=d.pool)){stat.afterSupplyWithDistance++;if(!d.inside)stat.afterBothWithDistance++}
      if(d.inside){
        if(P.includes(2))stat.with2++;
        if(P.length===1&&P[0]===2)stat.only2++;
        if(R.length===1&&R[0]===2)stat.only2AfterL++;
      }
    }
    assert.equal(stat.area,stat.H+stat.AH+stat.AHB);
    out[name]=stat;
  }
  return out;
}
const ans={controls:controls(),boundaryGrid:edges()};
if(process.argv[2])ans.baseline=baseline(process.argv[2]);
console.log(JSON.stringify(ans,null,2));

