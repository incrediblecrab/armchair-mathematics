```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
from subprocess import run, PIPE, STDOUT
from math import factorial
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Finish J2 without assuming a list of maximal subgroups. Enumerate
# subgroups up to actual conjugacy, adjoining one element at a time.
N, n = 604800, 100
cycles = [
[[0,13],[1,35,15,18,17,29],[2,90,23,72,19,60],[3,45,20,88,11,89],
 [4,63,16,69,36,64],[5,68,8,91,30,57],[6,31],[7,9,22,24,25,21],
 [10,80,32,61,14,94],[12,87,26,65,28,38],[27,62,33,50,34,40],
 [37,70,66,99,84,76],[39,86,97,83,79,59],[41,92,55,98,44,77],
 [42,53,75,73,74,82],[43,52,46,49,58,56],[47,81,93,48,85,95],[51,78,67,54,71,96]],
[[0,26,32,78,53,87,31,17],[1,40],[2,68,11,82,23,16,6,77],
 [3,69,12,71,98,44,94,51],[4,56,45,80,65,34,30,89],[7,42,37,15,75,24,20,47],
 [8,27,9,76,91,58,83,13],[10,25,41,49,55,57,73,43],[14,79,88,81,84,61,86,35],
 [18,74,46,36],[19,60,21,29,67,85,38,54],[22,66,48,92,97,63,72,64],
 [28,95,59,50],[33,70,90,99],[52,96],[62,93]]]
gs = [Permutation(c, size=n) for c in cycles]
G = PermutationGroup(gs)
base, strong = G.schreier_sims_incremental()
assert G.order() == N and n**len(base) < 2**64
ss = [np.array(s.array_form, np.uint8) for s in strong]
I = np.arange(n, dtype=np.uint8)
P = I.reshape(1,n)
for b in base:
    ts, seen = [I], {b}
    for t in ts:
        for s in ss:
            v = int(s[t[b]])
            if v not in seen:
                seen.add(v)
                ts.append(s[t])
    P = P[:,np.stack(ts)].reshape(-1,n)
    ss = [s for s in ss if s[b] == b]
assert len(P) == N and np.array_equal(P[0], I)
og = [int(np.flatnonzero(np.all(P[:,base] == np.array(g.array_form)[base],axis=1))[0])
      for g in gs]
minidx = next(k for k in range(2,n+1) if (factorial(k)//2) % N == 0)
compiler = which("c++") or which("g++") or which("clang++")
print("J2 order",N,"base",base,"minimum index from divisibility",minidx,
      "native arithmetic backend",compiler,flush=True)

source = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using V=vector<int>;
using U=uint64_t;
int N,n,d,cap0;
V base,gg,iv,keyslot,cl,trans,ordr,ec,cc,mark;
vector<V> cent,conjmap;
vector<unsigned char>P,B;
vector<U> keys;
int maskh;
U mix(U k){ k=(k^(k>>30))*0xbf58476d1ce4e5b9ULL;
 k=(k^(k>>27))*0x94d049bb133111ebULL; return k^(k>>31); }
inline int findkey(U k){
 int i=mix(k)&maskh;
 while(keyslot[i]>=0){int a=keyslot[i]; if(keys[a]==k)return a; i=(i+1)&maskh;}
 abort();
}
inline int mul(int a,int b){
 const unsigned char *x=&B[(size_t)a*d],*y=&P[(size_t)b*n];
 U k=0; for(int j=0;j<d;j++) k=k*n+y[x[j]]; return findkey(k);
}
inline int cj(int a,int z){return mul(mul(iv[z],a),z);}
void readv(void* p,size_t s){assert(fread(p,1,s,stdin)==s);}
struct Sub{V members,gens,hist; bool extended;};
deque<Sub> subs;
map<V,V> byhist;
int stamp=0;
int regsub(V K,V gs){
 ++stamp; V hist(ec.size());
 for(int a:K){mark[a]=stamp; hist[cl[a]]++;}
 V &bucket=byhist[hist];
 for(int i:bucket){
   auto &H=subs[i];
   int best=-1; long long cost=1LL<<60;
   for(int a:H.members)if(a){
     long long c=(long long)hist[cl[a]]*cent[cl[a]].size();
     if(c<cost){cost=c;best=a;}
   }
   if(best<0)return i;
   int t=iv[trans[best]], c=cl[best];
   for(int b:K)if(cl[b]==c)for(int u:cent[c]){
     int z=mul(mul(t,u),trans[b]); bool ok=true;
     for(int s:H.gens)if(mark[cj(s,z)]!=stamp){ok=false;break;}
     if(ok)return i;
   }
 }
 int idx=subs.size(); bucket.push_back(idx);
 subs.push_back({move(K),move(gs),move(hist),false});return idx;
}
int orbitbound(const V& generators,int level,int cutoff){
 if(generators.empty() || level==d || cutoff<1)return 1;
 int a=base[level]; V pts={a},tr(n,-1);tr[a]=0;
 for(size_t j=0;j<pts.size();j++)for(int s:generators){
   int v=P[(size_t)s*n+pts[j]];
   if(tr[v]<0){tr[v]=mul(tr[pts[j]],s);pts.push_back(v);}
 }
 int m=pts.size(); if(m>cutoff || level+1==d)return m;
 V next;
 for(int u:pts){
   for(int s:generators){
     int v=P[(size_t)s*n+u];
     int t=mul(mul(tr[u],s),iv[tr[v]]);
     if(t && find(next.begin(),next.end(),t)==next.end())next.push_back(t);
     if(next.size()>=12)break;
   }
   if(next.size()>=12)break;
 }
 return m*orbitbound(next,level+1,cutoff/m);
}
int main(){
 int head[5];readv(head,sizeof head);
 N=head[0]; n=head[1]; d=head[2]; cap0=N/head[3]; gg.resize(head[4]);
 base.resize(d);readv(base.data(),4*d);readv(gg.data(),4*gg.size());
 P.resize((size_t)N*n);readv(P.data(),P.size());
 B.resize((size_t)N*d);keys.resize(N);int m=1;while(m<3*N)m*=2;
 maskh=m-1;keyslot.assign(m,-1);
 for(int a=0;a<N;a++){
   U k=0;for(int j=0;j<d;j++){int b=P[(size_t)a*n+base[j]]; B[(size_t)a*d+j]=b;k=k*n+b;}
   keys[a]=k;int i=mix(k)&maskh;while(keyslot[i]>=0){assert(keys[keyslot[i]]!=k);i=(i+1)&maskh;}keyslot[i]=a;
 }
 iv.resize(N);V inv(n);
 for(int a=0;a<N;a++){
   for(int j=0;j<n;j++)inv[P[(size_t)a*n+j]]=j;
   U k=0;for(int b:base)k=k*n+inv[b];iv[a]=findkey(k);assert(mul(a,iv[a])==0);
 }
 for(int s:gg){conjmap.emplace_back(N); for(int a=0;a<N;a++)conjmap.back()[a]=cj(a,s);}
 cl.assign(N,-1);trans.assign(N,0);ordr.resize(N);
 for(int a=0;a<N;a++)if(cl[a]<0){
   int i=ec.size(); ec.push_back(a); cl[a]=i;V q={a};
   for(size_t j=0;j<q.size();j++)for(size_t k=0;k<gg.size();k++){
     int b=conjmap[k][q[j]];if(cl[b]<0){cl[b]=i;trans[b]=mul(trans[q[j]],gg[k]);q.push_back(b);}
   }
   cent.emplace_back();
   for(int z=0;z<N;z++){
     bool ok=true;for(int b:base)if(P[(size_t)z*n+P[(size_t)a*n+b]]!=P[(size_t)a*n+P[(size_t)z*n+b]]){ok=false;break;}
     if(ok)cent.back().push_back(z);
   }
   assert(cent.back().size()*q.size()==(size_t)N);
   int o=1;for(int x=a;x;x=mul(x,a))++o;
   for(int x:q)ordr[x]=o;
 }
 vector<tuple<int,int,int>> cols;cc.assign(ec.size(),-1);mark.assign(N,0);
 for(size_t i=0;i<ec.size();i++)if(cc[i]<0){
   int a=ec[i],o=ordr[a];V powers={0};
   for(int x=a;x;x=mul(x,a))powers.push_back(x);
   int phi=0,same=0,c=cols.size();
   for(int k=0;k<o;k++)if(gcd(k,o)==1){
     int j=cl[powers[k]]; assert(cc[j]<0 || cc[j]==c);cc[j]=c;++phi;if(j==(int)i)++same;
   }
   int norm=same*cent[i].size();assert(norm%o==0 && N%norm==0);
   cols.emplace_back(o,norm/o,(N/norm)*phi);regsub(powers,a?V{a}:V{});
 }
 int unrestricted=0;V obs(cols.size());
 for(int c:cl)obs[cc[c]]++;
 for(size_t j=0;j<cols.size();j++){int w=get<2>(cols[j]);assert(obs[j]==w);unrestricted+=w;}
 assert(unrestricted==N);
 cout<<"Cyclic classes "<<cols.size()<<" unrestricted generator mass "<<unrestricted<<endl;
 V allowed;for(int k=1;k<=cap0;k++)if(N%k==0)allowed.push_back(k);
 subs[0].extended=true;
 V coset(N),seenel(N,0);int visit=0;
 for(size_t i=1;i<subs.size();i++){
   const V &H=subs[i].members,&sg=subs[i].gens;int h=H.size();
   V caps;for(int k:allowed)if(k>h && k%h==0)caps.push_back(k);if(caps.empty())continue;
   fill(coset.begin(),coset.end(),-1);V rr;
   for(int x=0;x<N;x++)if(coset[x]<0){int j=rr.size();rr.push_back(x);for(int s:H)coset[mul(s,x)]=j;}
   int nc=rr.size();assert(nc*h==N);
   V dc(nc,-1),drep,norm,offs={0},chunks;chunks.reserve(nc);
   for(int j=0;j<nc;j++)if(dc[j]<0){
     int v=drep.size();drep.push_back(rr[j]);dc[j]=v;
     size_t lo=chunks.size();chunks.push_back(j);
     for(size_t f=lo;f<chunks.size();f++)for(int s:sg){
       int b=coset[mul(rr[chunks[f]],s)];if(dc[b]<0){dc[b]=v;chunks.push_back(b);}
     }
     offs.push_back(chunks.size());if(chunks.size()==lo+1)norm.push_back(rr[j]);
   }
   int nd=drep.size();V done(nd),known(nd);done[0]=1;int tag=0;
   for(int j=1;j<nd;j++)if(!done[j]){
     int x=drep[j];
     for(int z:norm){int y=cj(x,z);done[dc[coset[y]]]=done[dc[coset[iv[y]]]]=1;}
     int div=lcm(h,ordr[x]);
     for(int z=0;z<h;z+=max(1,h/16))div=lcm(div,ordr[mul(H[z],x)]);
     int cap=0;for(int k:caps)if(k%div==0)cap=k/h;
     int count=1+offs[j+1]-offs[j];if(count>cap)continue;
     V gs=sg;gs.push_back(x);
     if(h<=64 && cap>200){
       // Each orbit factor divides the order of the next stabilizer.
       // Truncating its Schreier generators only weakens this exact sieve.
       int b=orbitbound(gs,0,cap*h);div=lcm(div,b);
       cap=0;for(int k:caps)if(k%div==0)cap=k/h;if(count>cap)continue;
     }
     ++tag;V q={0,j};known[0]=known[j]=tag;
     for(size_t f=1;f<q.size() && count<=cap;f++){
       int z=q[f];for(int e=offs[z];e<offs[z+1];e++){
         int w=dc[coset[mul(rr[chunks[e]],x)]];
         if(known[w]!=tag){known[w]=tag;q.push_back(w);count+=offs[w+1]-offs[w];if(count>cap)break;}
       }
     }
     if(count<=cap){
       V K;K.reserve(count*h);
       for(int z:q)for(int e=offs[z];e<offs[z+1];e++)
         for(int s:H)K.push_back(mul(s,rr[chunks[e]]));
       assert((int)K.size()==count*h && N%K.size()==0);
       regsub(move(K),move(gs));subs[i].extended=true;
     }
   }
   if(i%40==0)cout<<"Processed proper classes "<<i<<"; discovered "<<subs.size()<<endl;
 }
 long long nsub=1;int nr=0;V margins;
 for(auto &H:subs){
   int h=H.members.size();
   if(H.extended)continue;
   int idx=N/h;V loc(cols.size());
   for(int a:H.members)loc[cc[cl[a]]]++;
   int D=0; long long checksum=0;V omit;
   for(size_t c=0;c<cols.size();c++){
     auto [o,diag,w]=cols[c];long long y=(long long)idx*loc[c];assert(y%w==0);
     if(y==0){D+=w;omit.push_back(c);} checksum+=y;
     if(o==1)assert(y/w==idx);
   }
   assert(checksum==N);
   long long margin=325LL*D-89LL*N;
   cout<<"|H|="<<h<<" index="<<idx<<" D="<<D<<" delta="<<D/gcd(D,N)<<"/"<<N/gcd(D,N)
       <<" margin="<<margin<<" omitted (column,order,diagonal,mass):";
   for(int c:omit){auto [o,diag,w]=cols[c];cout<<" ("<<c<<","<<o<<","<<diag<<","<<w<<")";}
   if(margin<=0){cout<<" H generators (permutation images):";for(int s:H.gens){
     cout<<" [";for(int j=0;j<n;j++)cout<<(int)P[(size_t)s*n+j]<<",";cout<<"]";}}
   cout<<endl;nr++;
 }
 cout<<"Exhausted J2: "<<subs.size()+1<<" subgroup classes including G; "<<nr<<" maximal classes."<<endl;
}
'''
if compiler:
    with TemporaryDirectory() as td:
        src, exe = Path(td)/"audit.cpp", Path(td)/"audit"
        src.write_text(source)
        result = run([compiler,"-std=c++17","-O3",str(src),"-o",str(exe)],
                     stdout=PIPE,stderr=STDOUT,text=True,timeout=40)
        assert result.returncode == 0, result.stdout
        header = np.array([N,n,len(base),minidx,len(og),*base,*og],np.int32)
        from subprocess import TimeoutExpired
        try:
            result = run([str(exe)],input=header.tobytes()+P.tobytes(),
                         stdout=PIPE,stderr=STDOUT,timeout=247)
            print(result.stdout.decode(),flush=True)
            assert result.returncode == 0, result.returncode
        except TimeoutExpired as err:
            print((err.stdout or b"").decode(),"J2 lattice run reached the time limit.")
else:
    print("Native kernel unavailable; this run does not establish exhaustion.")
```
