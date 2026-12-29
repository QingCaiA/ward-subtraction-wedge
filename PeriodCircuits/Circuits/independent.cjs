// Independent literal mex. The table's q only hints at a safe initial buffer size.
// Minimal periods of O and G are measured separately with the failure function.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const ref=require('./benchmark.json')
const digest=()=>require('node:crypto').createHash('sha256')
function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}
const mex=Array.from({length:16},(_,n)=>[0,1,2,3,4].find(k=>!(n&(1<<k))))
function shortest(A,i,p){
 const F=new Int32Array(p)
 let k=0
 for(let j=1;j<p;j++){
  while(k&&A[i+j]!==A[i+k])k=F[k-1]
  if(A[i+j]===A[i+k])k++
  F[j]=k
 }
 return p%(p-k)===0?p-k:p
}
function solve(a,b,c,start=0){
 let m=a+b,h=a+c,big=b+c,n=Math.max(12*c,start+6*big+3*c)
 for(;;n*=2){
  if(n>8e7)throw Error('state size limit')
  const G=new Uint8Array(n+c),O=new Uint8Array(n+c)
  G.fill(4,0,c)
  for(let i=c;i<G.length;i++){
   const u=G[i-a],v=G[i-b],w=G[i-c]
   const r=mex[((1<<u)|(1<<v)|(1<<w))&15]
   G[i]=r;O[i]=+(r===0)
  }
  let periods=[]
  for(const X of [O,G]){
   const end=n+c
   let P=0
   for(const s of [m,h,big]){
    let i=end-c
    while(i<end&&X[i]===X[i-s])i++
    if(i===end){P=s;break}
   }
   if(!P)break
   const p=shortest(X,end-P,P)
   let q=end-p
   while(q>c&&X[q-1]===X[q-1+p])q--
   assert(q<=end-p-c)
   periods.push([p,q-c])
  }
  if(periods.length<2)continue
  const [[p,q],[pG,Q]]=periods
  assert.equal(p,pG)
  const tag=[m,h,big].map((s,i)=>s%p?'':'AHB'[i]).join('')
  const at=q+(p-q%p)%p
  return {p,q,Q,tag,O:O.slice(c+at,c+at+p)}
 }
}
function verify(a,b,c,g,repeat){
 const {O,p,tag}=g,d=p*repeat
 const [u,v,w]={A:[a,b,c],H:[a,c,b],B:[b,c,a]}[tag]
 const E=u+w,F=v+w
 const R=[],T=[],paint=new Uint8Array(d)
 for(let i=0;i<d;i++){
  if(O[i%p]&&O[(i+E-v)%p]){paint[i]=1;R.push(i)}
  if(O[(i+u)%p]&&O[(i+F)%p]){assert(!paint[i]);paint[i]=2;T.push(i)}
 }
 const r=R.length,t=T.length,M=r+t,K=(t*E+r*F)/d
 assert(r&&t&&Number.isInteger(K))
 const z=O.reduce((m,x)=>m+x,0)*repeat
 assert.equal(2*z+M,d)
 const C=gcd(gcd(r,t),K)
 if(a%2&&b%2&&c%2)assert.equal(C%2,0)
 const visited=new Uint8Array(d)
 let sets=0
 for(let i=0;i<d;i++)if(paint[i]&&!visited[i]){
  sets++
  let n=0,x=0,y=0,j=i
  while(!visited[j]){
   visited[j]=1;n++;x+=+(paint[j]===1)
   const A=paint[(j+E)%d]===2,B=paint[(j+F)%d]===1
   assert(A!==B)
   y+=A?E:F
   j=(j+(A?E:F))%d
  }
  assert.equal(j,i);assert.equal(n*C,M);assert.equal(x*C,r);assert.equal(y*C,K*d)
 }
 assert.equal(sets,C)
 if(repeat===1){
  const all=new Int32Array(p)
  for(const i of R)for(const j of T)all[(p+j-i)%p]++
  for(let i=1;i<M;i++){
   const z=i*r/M,h=Math.floor(z),s=(i*E+h*(F-E))%p
   if(h!==z){
    assert(all[s]>=C);assert(all[(2*p-s-(F-E)%p)%p]>=C)
   } else if(s){
    assert(all[s]&&all[p-s]&&all[(s+p-(F-E)%p)%p]&&all[(2*p-s-(F-E)%p)%p])
   }
  }
 }
 return {C,r,t,K}
}
function runner(){
 const stats={},examples=[]
 function group(name){
  let n=0,count=0,more=0,single=0,odd=0,stress=0,make=0,taglist={}
  const hash=digest()
  function read(a,b,c,expected){
   const g=solve(a,b,c,expected?expected[1]:0),{p,q,Q,tag}=g
   if(expected)assert.deepEqual([p,q,tag],expected,[a,b,c].join(','))
   n++;taglist[tag]=(taglist[tag]||0)+1
   const z=[a+b,a+c,b+c].filter(s=>s%p===0).reduce(gcd)
   assert.equal(z,p)
   let v=null
   if(tag.length===1){
    single++;v=verify(a,b,c,g,1);count+=v.C;more+=+(v.C>1)
    if(a%2&&b%2&&c%2)odd++
    if(name==='extra'||single%31===0){verify(a,b,c,g,2);stress++}
   }
   hash.update([a,b,c,p,q,Q,tag,v?.C,v?.r,v?.t,v?.K].join(',')+'\n')
   if(name==='extra'&&n<6)examples.push({a,b,c,p,q,Q,tag,...v})
   make+=q
  }
  function close(){
   stats[name]={n,single,cycles:count,more,odd,doubleWindows:stress,tags:taglist,prefixSum:make,resultHash:hash.digest('hex')}
   console.log(name,stats[name])
  }
  return {read,close}
 }
 for(const [name,table] of Object.entries(ref.reference)){
  const g=group(name),data=fs.readFileSync(path.join(process.argv[2],name+'.csv'))
  assert.equal(digest().update(data).digest('hex'),table.hash)
  for(const ln of data.toString('utf8').trimEnd().split(/\r?\n/).slice(1)){
   const r=ln.split(',')
   g.read(+r[0],+r[1],+r[2],[+r[3],+r[4],r[5]])
  }
  g.close()
 }
 const ex=group('extra')
 for(const m of [[53,110,127],[65,133,143],[75,153,169],[64,136,163],[73,151,171]])ex.read(...m)
 for(let W=8;W<=64;W+=2)for(const k of [2,3,4,7,10,19,28,51])for(const g of [1,2,3]){
  const a=(k+1)*W-5
  ex.read(g*a,g*(2*a+3),g*(2*a+3+W))
 }
 const disc=JSON.parse(fs.readFileSync(path.join(__dirname,'discovery.json'),'utf8'))
 for(const part of ['train','hold']){
  const seen=new Set()
  for(const v of disc[part]){
   const key=v.moves.join(',')
   if(seen.has(key))continue
   seen.add(key);ex.read(...v.moves)
  }
 }
 ex.close()
 const result={stats,examples}
 const file=path.join(__dirname,'mex.json')
 if(process.argv.includes('--save'))fs.writeFileSync(file,JSON.stringify(result,null,1))
 else assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),result)
 console.log('PASS direct mex, both periods and onsets, decompositions, contact counts')
}
runner()
