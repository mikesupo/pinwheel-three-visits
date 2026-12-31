// Check the saved witnesses without running local.cjs. Node built-ins only.
'use strict'
const assert=require('node:assert/strict'), fs=require('node:fs')
const file=process.argv[2]||'menus.json'
const rows=JSON.parse(fs.readFileSync(file,'utf8'))
const byB=new Map(rows.map(r=>[String(r.B),r]))
assert.equal(byB.size,rows.length)
function permute(n){
 let a=[[]]
 for(let k=1;k<=n;k++){
   const b=[]
   for(const v of a)for(let j=0;j<k;j++)b.push([...v.slice(0,j),k,...v.slice(j)])
   a=b
 }
 return a
}
// Sort new upper bounds. The first failed rank must be at least 2,
// and no changed task may require more than this failed rank.
function valid(A,B,Y){
 let r=[],k=0
 for(let i=0;i<A.length;i++){
   if(Y[i]<B[i])return false
   const v=B[i]-A[i]+Y[i]
   if(Y[i]!==B[i])k=Math.max(k,v)
   r.push(v)
 }
 r.sort((x,y)=>x-y)
 const t=r.findIndex((x,i)=>x>i+1)
 return Math.max(k,2)<=(t<0?A.length+1:t+1)
}
let total=0, exceptional=0, limit=0, raw=0
for(let n=1;n<=8;n++){
 const all=permute(n)
 function check(B){
   const row=byB.get(String(B));assert(row)
   assert.deepEqual(row.B,B);byB.delete(String(B))
   const expected=Array.from({length:n},(_,i)=>i+1)
   for(const Y of row.menu)assert.deepEqual([...Y].sort((x,y)=>x-y),expected)
   const bad=new Set(row.exceptions.map(String))
   assert.equal(bad.size,row.exceptions.length)
   for(const A of all){
     if(n<8)total++
     const ok=row.menu.some(Y=>valid(A,B,Y))
     if(n===8&&A.some((v,i)=>v>=i+5)){limit++;assert(ok)}
     if(!ok){
       assert.equal(n,8);assert(bad.delete(String(A)))
       assert(!all.some(Y=>valid(A,B,Y)))
       exceptional++
     }
   }
   assert(!bad.size)
 }
 function build(B,lo){
   if(B.length===n){check(B);return}
   for(let j=lo;j<=B.length;j++)build(B.concat(j),j+1)
 }
 build([],n===8?0:1-n)
 if(n<=7){
   function count(left,cap,remaining){
     if(!left){raw+=all.length;return}
     for(let i=1;i<=Math.min(cap,remaining);i++)count(left-1,i,remaining-i)
   }
   count(n,7,7)
 }
}
assert.equal(byB.size,0)
assert.deepEqual([total,limit,exceptional,raw],[8997307,34176,13,7225])
console.log({total,limit,exceptional,raw})
