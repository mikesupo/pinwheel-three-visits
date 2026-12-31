// S.A.I.L. Michael S. Moniz / Three visits / 2026-12-26
// node local.cjs   -- no packages, no external data. Arrays are in b-order.
'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs')
function permutations(n){
 const p=[],a=[]
 function go(mask){
   if(!mask){p.push(a.slice());return}
   for(let j=0;j<n;j++)if(mask&(1<<j)){
     a.push(j+1);go(mask^(1<<j));a.pop()
   }
 }
 go((1<<n)-1);return p
}
function works(B,A,Y){
 const n=A.length,counts=Array(n+1).fill(0)
 let threshold=2
 for(let i=0;i<n;i++){
   if(Y[i]<B[i])return false
   const upper=Y[i]+B[i]-A[i]
   if(Y[i]>B[i])threshold=Math.max(threshold,upper)
   if(upper<=n)counts[Math.max(1,upper)]++
 }
 let seen=0
 for(let j=1;j<threshold;j++){
   seen+=counts[j]
   if(seen<j)return false
 }
 return true
}
const record=[]
let total=0,small=0
for(let n=1;n<=8;n++){
 const orders=permutations(n)
 let patterns=0,cases=0,miss=0,forced=0
 function check(e){
   const B=e.map((v,i)=>i+1-v)
   const choices=orders.filter(Y=>Y.every((v,i)=>v>=B[i])).reverse()
   const menu=[],exceptions=[]
   patterns++
   for(const A of orders){
     cases++
     if(n===8 && A.some((v,i)=>i-v<=-5))forced++
     if(menu.some(Y=>works(B,A,Y)))continue
     const Y=choices.find(y=>works(B,A,y))
     if(Y)menu.push(Y)
     else{
       miss++;exceptions.push(A)
       assert(n===8 && A.every((v,i)=>i-v>=-4))
     }
   }
   if(e.reduce((x,y)=>x+y,0)<=7)small+=orders.length
   record.push({B,menu,exceptions})
 }
 function gen(e,k){
   if(e.length===n){check(e);return}
   for(let i=1;i<=k;i++)gen([...e,i],i)
 }
 gen([],n===8?1:n)
 console.log({n,patterns,cases,miss,forced})
 assert.equal(miss,n===8?13:0)
 if(n<8)total+=cases
}
// The clipped table merges deficit patterns differing only above n.
assert.equal(small,7183)
console.log({total,small})
fs.writeFileSync('menus.json',JSON.stringify(record)+'\n')
