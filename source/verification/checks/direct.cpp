// S.A.I.L. | Michael S. Moniz | Astra (ChatGPT) | local search
// Self-contained local search. No menus, saved certificates or Lean tables.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
using Row=array<int,8>;
bool admissible(int q, const Row& y, const Row& b){
 for(int i=0;i<q;i++) if(y[i]<b[i])return false;
 return true;
}
bool counts(int q,const Row& a,const Row& b,const Row& y){
 // Histogram of releases, with all releases <= 1 in bucket 1.
 // Column legality is checked separately. Larger than q contributes
 // to no count. An unchanged late entry alone imposes no deadline.
 int need=1,hist[9]={};
 for(int i=0;i<q;i++){
  int u=y[i]+b[i]-a[i];
  if(y[i]>b[i])need=max(need,u-1);
  if(u<=q)hist[max(1,u)]++;
 }
 if(need>q)return false;
 int seen=0;
 for(int j=1;j<=need;j++){
  seen+=hist[j];
  if(seen<j)return false;
 }
 return true;
}
int main(){
 long total=0;
 for(int q=1;q<=8;q++){
  Row id{}; iota(id.begin(),id.begin()+q,1);
  Row a=id; vector<Row> perms;
  do{perms.push_back(a);}while(next_permutation(a.begin(),a.begin()+q));
  long pairs=0,bad=0,restricted=0,pinned=0,tuples=0;
  // Select q integers from [1-q,q-1] by subset bits. Keep b[i] <= i.
  for(unsigned mask=1;mask<(1u<<(2*q-1));mask++){
   if(__builtin_popcount(mask)!=q)continue;
   Row b{};int k=0;
   for(int j=0;j<2*q-1;j++)if((mask>>j)&1)b[k++]=1-q+j;
   bool ok=true;
   for(int i=0;i<q;i++)if(q==8?b[i]!=i:b[i]>i)ok=false;
   if(!ok)continue;
   tuples++;
   vector<Row> legal;
   for(auto y:perms)if(admissible(q,y,b))legal.push_back(y);
   assert(!legal.empty());
   for(auto x:perms){
    pairs++;
    // Move successes to the front. No legal candidate is dropped.
    size_t j=0;
    while(j<legal.size()&&!counts(q,x,b,legal[j]))j++;
    bool pass=j!=legal.size();
    if(pass)swap(legal[0],legal[j]);
    if(q<8){assert(pass);continue;}
    int lo=8; bool pin=false;
    for(int i=0;i<8;i++){lo=min(lo,b[i]-x[i]);pin|=b[i]-x[i]==-5;}
    if(lo<=-5){restricted++;assert(pass);}
    if(pin){pinned++;assert(pass);}
    if(!pass){
     bad++; cout<<"no local witness A=";
     for(int n:x)cout<<n;
     cout<<" min="<<lo<<" legal columns exhausted="<<legal.size()<<"\n";
    }
   }
  }
  cout<<"q="<<q<<" tuples="<<tuples<<" pairs="<<pairs<<" failures="<<bad<<"\n";
  if(q<8)total+=pairs;
  else{
   cout<<"at most -5: "<<restricted<<", contains -5: "<<pinned<<"\n";
   assert(pairs==40320&&restricted==34176&&pinned==16296&&bad==13);
  }
 }
 cout<<"total for 1 through 7: "<<total<<"\n";
 assert(total==8997307);
}
