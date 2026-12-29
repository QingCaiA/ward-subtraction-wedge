// Independent single-heap NOR and integer enumeration, no code imported from the Python filter.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),crypto=require('node:crypto')
const report=require('./benchmark.json')
function gcd(a,b){while(b){const c=a%b;a=b;b=c}return a}
const digest=()=>crypto.createHash('sha256')
function ledger(a,b,c,n){
 const Z=new Uint8Array(n+b+c)
 for(let i=0;i<Z.length;i++) Z[i]=+( !(Z[i-a]||Z[i-b]||Z[i-c]) )
 function I(d,l){
  let v=0
  for(let j=0;j<d;j++)v+=Z[n+j]
  for(let j=0;j<l;j++)v-=Z[n+j]*Z[n+j+d-l]
  return v
 }
 return [I(a+b,c),I(a+c,b),I(b+c,a)]
}
function judge(m,u,v,w,cap,early,odd,g,a){
 const D=(u+v)/m,E=u+w,F=v+w
 const [s,e,f]=early
 let max=0
 const space=y=>Math.min(y%D,D-y%D)
 for(let z=Math.ceil(s/m);2*z<D-1;z++){
  const M=D-2*z
  for(let R=1;R<M;R++){
   const T=M-R,X=m*z,Y=(E*z-v*R)/D,Z=(F*z-u*T)/D
   if(Y<e)break
   if(!Number.isInteger(Y)||!Number.isInteger(Z)||Z<f)continue
   if(X+Y-Z<s+e-f||X+Z-Y<s+f-e||Y+Z-X<e+f-s) continue
   const K=(F*R+E*T)/D
   assert(Number.isInteger(K))
   const C=gcd(gcd(R,T),K)
   let minimum=D,integral=true
   for(let i=1;i<M;i++){
    const b=i*R/M,y=Math.floor(b),x=Math.ceil(b)
    if(y!==x){
     minimum=Math.min(minimum,space(i*E+(F-E)*x),space(i*E+(F-E)*y))
     if(minimum<m*g)break
    } else {
     const mid=i*E+(F-E)*x
     if(mid%D&&(space(mid)<Math.min(a,2*m)||Math.min(space(mid+F-E),space(mid+E-F))<m*g))integral=false
    }
   }
   if(minimum<m*g)continue
   max=Math.max(max,1)
   if(m*C>cap||odd&&(R%2||T%2||K%2))continue
   max=Math.max(max,2)
   if(minimum<m*C)continue
   max=Math.max(max,3)
   if(integral)return 4
  }
 }
 return max
}
function inspect(row){
 const [a,b,c,S]=row.slice(0,4).map(Number),tag=row[5],x=b-2*a,W=c-b,k=Math.floor((b-a)/W),r=(b-a)%W,g=gcd(a,gcd(b,c))
 const prime=row[15].trim().split(/ +/).map(Number)
 const lists=[[],[],[],[],[]]
 if(W>=2*r&&W%r<=x&&2*x+W%r<=r)return lists
 const T=new Uint8Array(W)
 for(let j=r-x;j<r;j++){
  let n=j
  while(!T[n]){
   T[n]=1
   if(n<x||n>=W-x)break
   n=(n+r)%W
  }
 }
 if(!T.some((t,i)=>t&&T[(i+x)%W]))return lists
 const [A,H,B]=ledger(a,b,c,k*(a+c))
 const [u,v,w,s,e,f]=({A:[a,b,c,A,H,B],H:[a,c,b,H,A,B],B:[b,c,a,B,A,H]})[tag]
 assert.equal(S,u+v)
 const cap=tag==='H'?Math.floor((W-r+Math.min(r-x,2*Math.max(0,r-2*x)))/2):Math.min(x,r-x,W-r,W-2*x)
 const test=m=>judge(m,u,v,w,cap,[s,e,f],a%2&&b%2&&c%2,g,a)
 for(const m of prime){
  if(m*g>cap)continue
  const l=test(m)
  for(let i=0;i<3&&i<l;i++)lists[i].push(m)
 }
 if(lists[2].length)for(let m=2;m*g<=cap;m++){
  if(S%(m*g))continue
  let y=m
  for(const p of lists[2])while(y%p===0)y/=p
  if(y>1||test(m)<4)continue
  lists[3].push(m)
  if(tag==='B'&&!(m%2)&&S%4===2&&S>(3*W+2*x)*(W+x))continue
  if(x/g===3&&W/g>=8&&W/g%2===0&&(W-r)/g===2)continue
  lists[4].push(m)
 }
 return lists
}
let total=0,singles=0
for(const [name,data] of Object.entries(report.reference)){
 const raw=fs.readFileSync(path.join(process.argv[2],name+'.csv'))
 assert.equal(digest().update(raw).digest('hex'),data.hash)
 const hash=digest(),stats=Object.fromEntries([...'AHB'].map(x=>[x,Array.from({length:5},()=>[0,0])]))
 for(const line of raw.toString('utf8').trimEnd().split(/\r?\n/).slice(1)){
  const row=line.split(','),tag=row[5]
  total++
  if(tag.length!==1)continue
  singles++
  if(+row[9]||!row[15])continue
  const s=inspect(row)
  hash.update(JSON.stringify(s)+'\n')
  s.forEach((v,i)=>{stats[tag][i][0]+=+(v.length>0);stats[tag][i][1]+=+v.some(x=>x%2===0)})
 }
 assert.deepEqual(stats,data.stats)
 const sum=hash.digest('hex')
 assert.equal(sum,data.decisions)
 console.log(name,'all candidate lists match',sum)
}
assert.equal(total,report.rows);assert.equal(singles,report.singles)
console.log('PASS',total,'rows and',singles,'single hits')
