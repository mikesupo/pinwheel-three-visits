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
 console.log("rows",x,y,z,"widths",changes);all++;if(D===6)six++;if(D===7)seven++
}

// Review 02 example and two physical words exercising the larger blocks.
function demo(tasks,word,f){
 const n=tasks.length
 const w=[...tasks].map(t=>[...word].flatMap((x,j)=>x===t?[j+1]:[]))
 w.forEach((v,i)=>assert(v.length===3&&Math.min(v[1]-v[0],v[2]-v[1])>=f[i]))
 return w
}
const f=[6,8,5,7,4,7,4],names='ABCDEFP'
const w=demo(names,'ABCDEFACEBDPFACEPBDFP',f)
demo(names,'ABDEFCPAEBDCFPEACBDPF',f)
assert.equal([...names].filter((x,i)=>'CEBDAFP'.indexOf(x)+1+f[i]-7<=3).length,2)
solve(w,f,6)
const g=[4,9,9,9,9,8,8,8,5],labels='PABCDEFGR'
const w8=demo(labels,'ABCDPEFGP'+'ABCDEFGRP'+'ABCRDEFGR',g)
assert.equal(g.slice(1).reduce((s,x)=>s+9-x,0),7)
solve(w8,g,0)
demo(labels,'ABCDEFGRP'+'ABCDEFGPR'+'ABPCDEFRG',g)
const g7=[7,7,7,7,7,7,7,1]
solve(demo('ABCDEFGP','ABCDEFGA'+'BCDEFGPP'+'ABCDEFGP',g7),g7,7)
console.log('Review and boundary controls passed')
