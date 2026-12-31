// Construct the three rows from time triples. Node.js, no dependencies.
'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs')
const cert=new Map(JSON.parse(fs.readFileSync('menus.json','utf8')).map(r=>[String(r.B),r.menu]))
const seq=n=>Array.from({length:n},(_,i)=>i)
let expanded=0,both=0,six=0,seven=0,all=0,maxBlock=0,widthOnly=0
function solve(w,f,P){
 const n=w.length,ids=seq(n)
 const d=f.map(x=>x-n)
 const D=d[P]-d.reduce((x,y)=>x+y,0)
 const rest=ids.filter(i=>i!==P).sort((i,j)=>w[i][1]-w[j][1])
 let p=0
 while(p<n-1&&w[rest[p]][1]-n<=p+1)p++
 const L=rest.slice(0,p),R=rest.slice(p).reverse()
 const y=[], changes=[]
 function end(rev,group){
    const A=i=>rev?3*n+1-w[i][2]:w[i][0]
    const B=i=>rev?2*n+1-w[i][1]:w[i][1]-n
    const h=group.length+1
    const ell=-group.reduce((sum,i)=>sum+d[i],0)
    const r=D-ell
    assert(ell>=0&&r>=0)
    const absorb=B(P)<h && h+d[P]>2
    const block=absorb?[...group,P].sort((i,j)=>B(i)-B(j)):group.filter((i,j)=>B(i)<j+1)
    const q=block.length
    if(absorb){
      expanded++
      assert(h+d[P]<=Math.min(ell,ell+2*r-h))
      assert(q<=8)
      if(q===8)assert(h===8&&d[P]===-5&&ell===3&&r===4)
    }else assert(q<=ell)
    maxBlock=Math.max(maxBlock,q)
    changes.push(q)
    const put=(i,k)=>{y[i]=rev?n+1-k:k}
    if(!absorb)group.slice(q).forEach((i,j)=>put(i,q+j+1))
    if(q){
      const b=block.map((i,j)=>Math.max(B(i),j+1-q))
      const a=block.map(i=>1+block.filter(t=>A(t)<A(i)).length)
      const menu=cert.get(String(b));assert(menu)
      const choice=menu.find(Y=>{
        const v=Y.map((z,j)=>z+b[j]-a[j])
        const t=Math.max(2,...v.filter((_,j)=>Y[j]>b[j]))
        const sorted=v.slice().sort((x,y)=>x-y)
        return t<=q+1 && sorted.slice(0,t-1).every((x,j)=>x<=j+1)
      })
      assert(choice)
      block.forEach((i,j)=>put(i,choice[j]))
    }
    return absorb
 }
 const left=end(false,L),right=end(true,R)
 assert(!(left&&right))
 if(!left&&!right)y[P]=p+1
 if(changes.every(x=>x>0))both++
 function outer(rev){
   const v=i=>(rev?n+1-y[i]:y[i])+d[i]
   const list=ids.slice().sort((i,j)=>v(i)-v(j))
   return ids.map(i=>rev?n-list.indexOf(i):list.indexOf(i)+1)
 }
 const x=outer(true),z=outer(false)
 for(const row of [x,y,z])assert(row.length===n&&new Set(row).size===n&&row.every(t=>t>=1&&t<=n))
 for(const i of ids)assert(x[i]+d[i]<=y[i]&&y[i]+d[i]<=z[i])
 all++;if(D===6)six++;if(D===7)seven++
}
function run(n){
 const w=seq(n).map(()=>[]),count=seq(n).map(()=>0),f=seq(n)
 let words=0
 function visit(){
   words++
   let slack=0,lo=3*n
   for(let i=0;i<n;i++){
     const v=w[i],u=Math.min(v[1]-v[0],v[2]-v[1]);f[i]=u
     slack+=n-u;lo=Math.min(lo,u)
   }
   if(slack+lo-n>7)return
   for(let P=0;P<n;P++)if(slack+f[P]-n<=7)solve(w,f,P)
 }
 function rec(t,k){
   if(t===3*n+1){visit();return}
   for(let i=0;i<Math.min(k+1,n);i++){
     const j=count[i];if(j>=3)continue
     w[i][j]=t;count[i]++;rec(t+1,Math.max(k,i+1));count[i]--
   }
 }
 rec(1,0)
 console.log({n,words,all,six,seven,expanded,both,maxBlock})
}
for(let n=2;n<=Number(process.argv[2]||5);n++)run(n)
