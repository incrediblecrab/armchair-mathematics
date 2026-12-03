```python
from pathlib import Path
import tempfile, subprocess, base64, zlib
import numpy as np
from itertools import permutations

# Measure how much of the full deletion census the 17 certified oriented
# tables already cover, by semantic containment, not exact state equality.
lib=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;using G=array<U,16>;using P=vector<U>;
int f(U x){return __builtin_ctz(x);}int pc(U x){return __builtin_popcount(x);}
void e(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
U adj(const G&g,U s){U t=0;for(;s;s&=s-1)t|=g[f(s)];return t;}
string enc(const G&g,P v){
 string s(1,char(63+v.size()));int z=0,k=0;
 for(unsigned j=1;j<v.size();j++)for(unsigned i=0;i<j;i++){z=2*z+((g[v[j]]>>v[i])&1);if(++k==6){s+=char(63+z);z=k=0;}}
 if(k)s+=char(63+(z<<(6-k)));return s;
}
G dec(string s){G g{};int k=0;for(int j=1;j<s[0]-63;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)e(g,i,j);return g;}
string visit(const G&g,P p){
 for(unsigned j=0;j<p.size();j++){U spl=p[j];bool split=false;P q;
  for(U c:p){if(!(c&(c-1))){q.push_back(c);continue;}U a[4]={};
   for(U z=c;z;z&=z-1)a[pc(g[f(z)]&spl)]|=z&-z;
   int k=0;for(U h:a)if(h){q.push_back(h);++k;}split|=k>1;}
  if(split){p.swap(q);j=-1;}}
 int b=-1;for(int i=0;i<(int)p.size();i++)if(pc(p[i])>1&&(b<0||pc(p[i])<pc(p[b])))b=i;
 if(b<0){for(U&x:p)x=f(x);return enc(g,p);}
 U done=0;string best;
 for(U z=p[b];z;z&=z-1){U a=z&-z;int v=f(a);bool skip=false;
  for(U t=done;t;t&=t-1)if(!((g[f(t)]^g[v])&~(a|(t&-t)))){skip=true;break;}
  if(skip)continue;done|=a;auto q=p;q[b]^=a;q.insert(q.begin()+b,a);
  string s=visit(g,q);if(best.empty()||s<best)best=s;}return best;
}
string canon(const G&g,int n){
 map<array<int,6>,U> groups;
 for(int i=0;i<n;i++){U seen=1u<<i,l=seen;array<int,6> key{};
  for(int r=0;r<3;r++){l=adj(g,l)&~seen;seen|=l;int m=0;for(U z=l;z;z&=z-1)m+=pc(g[f(z)]&l);
   key[2*r]=pc(l);key[2*r+1]=m;}groups[key]|=1u<<i;}
 P p;for(auto kv:groups)p.push_back(kv.second);return visit(g,p);
}
void grow(vector<set<string>>&base,int n){
 for(auto&s:base[n]){G g=dec(s);vector<pair<int,int>>es;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)es.emplace_back(i,j);
  for(unsigned i=0;i<es.size();i++){auto [a,b]=es[i];
   for(unsigned j=0;j<i;j++){auto[c,d]=es[j];G h=g;e(h,a,b);e(h,c,d);e(h,a,n);e(h,b,n);e(h,c,n+1);e(h,d,n+1);e(h,n,n+1);base[n+2].insert(canon(h,n+2));}
   if(n+4<=16){G h=g;e(h,a,b);e(h,a,n);e(h,b,n+1);for(int t=n;t<n+2;t++){e(h,t,n+2);e(h,t,n+3);}e(h,n+2,n+3);base[n+4].insert(canon(h,n+4));}
   if(n+6<=16){G h=g;e(h,a,b);e(h,a,n);e(h,b,n);e(h,n,n+1);e(h,n+1,n+2);e(h,n+1,n+3);
    for(int x=n+2;x<n+6;x++)for(int y=n+2;y<x;y++)if(x!=n+3||y!=n+2)e(h,x,y);base[n+6].insert(canon(h,n+6));}
  }}
}
int st(int k,int c,int d){return k==2?12+d-1:k==3?15+c-1:k*6+(c-1)*3+d-1;}
U supp[17],uni[1<<17],ok[8][8];
void init(){
 for(int x=0;x<8;x++)for(int y=0;y<8;y++)for(int p=0;p<4;p++){int b=2*p;if((!(x&b)&&!(y&~b))||(!(y&b)&&!(x&~b)))ok[x][y]|=1<<p;}
 for(int k=0;k<4;k++)for(int c=0;c<3;c++)for(int d=0;d<4;d++)if((c==0)==(k==2)&&(d==0)==(k==3))
  for(int i=0;i<24;i++)if((k>=2||k==i/12)&&c>=i%12/4&&d>=i%4)supp[st(k,c,d)]|=1u<<i;
 for(U m=1;m<(1<<17);m++)uni[m]=supp[f(m)]|uni[m&(m-1)];
}
struct Pack{U m;int t;};
void packs(const array<G,4>&b,int r,U av,U m,vector<Pack>&out){
 int t=0;for(int i=2;i>=0;i--){int d=0;while(d<r&&!(b[d][i]&m))d++;t=(r+1)*t+d;}out.push_back({m,t});
 while(av){U a=av&-av;av^=a;packs(b,r,av&~b[r][f(a)],m|a,out);}
}
int low(const G&g,U rem){
 int ret=15;while(rem&&ret){U l=rem&-rem,s[2]={};int j=0;
  while(l){s[j]|=l;rem^=l;U t=adj(g,l);if(t&s[j])return 0;l=t&rem;j^=1;}
  ret&=ok[s[0]&7][s[1]&7];}return ret;
}
using M=array<U,48>;
array<M,6> mats(const G&g,int n){
 U full=(1u<<n)-1;array<G,4>b{};for(int i=0;i<n;i++){b[0][i]=1u<<i;for(int r=1;r<4;r++)b[r][i]=b[r-1][i]|adj(g,b[r-1][i]);}
 vector<Pack>cs,ds;packs(b,2,full,0,cs);packs(b,3,full,0,ds);
 vector<unsigned char>memo(1<<n,255);unsigned char pat[27][64]={};
 for(auto c:cs)for(auto d:ds)if(!(c.m&d.m)){auto&m=memo[full^c.m^d.m];if(m==255)m=low(g,full^c.m^d.m);pat[c.t][d.t]|=m;}
 U sig[3][17][17]={};
 for(int cd=0;cd<27;cd++)for(int dd=0;dd<64;dd++)if(pat[cd][dd])for(int a=0;a<8;a++){
  if(!(pat[cd][dd]>>(((a&1)?a^7:a)/2)&1))continue;int x=cd,y=dd,s[3];
  for(int i=0;i<3;i++){int c=x%3,d=y%4;x/=3;y/=4;s[i]=st(!c?2:!d?3:a>>i&1,c,d);}
  for(int i=0;i<3;i++)sig[i][s[(i+1)%3]][s[(i+2)%3]]|=1u<<s[i];
 }
 array<M,6>out{};array<int,3>p={0,1,2};int pi=0;
 do{int k=p[2];bool rev=p[0]!=(k+1)%3;
  for(int h=0;h<2;h++){U accept=h?54:63;
   for(int a=0;a<17;a++){U rhs=0;for(int c=0;c<17;c++)if((rev?sig[k][c][a]:sig[k][a][c])&accept)rhs|=1u<<c;
    for(U z=supp[a];z;z&=z-1)out[pi][24*h+23-f(z)]|=uni[rhs];}}
  ++pi;}while(next_permutation(p.begin(),p.end()));return out;
}
int main(){
 init();vector<set<string>>base(17);G k{};for(int i=0;i<4;i++)for(int j=0;j<i;j++)e(k,i,j);base[4].insert(canon(k,4));
 ofstream keys("keys"),out("mats",ios::binary);
 for(int n=4;n<=16;n+=2){for(auto&s:base[n]){G g=dec(s);for(int v=0;v<n;v++){
  U ports=g[v];if(adj(g,ports)&ports)continue;P a;for(U z=ports;z;z&=z-1)a.push_back(f(z));
  for(int j=0;j<n;j++)if(j!=v&&!(ports>>j&1))a.push_back(j);G h{};
  for(int i=0;i<n-1;i++)for(int j=0;j<i;j++)if(g[a[i]]>>a[j]&1)e(h,i,j);
  U seen=1,t;while((t=seen|adj(h,seen))!=seen)seen=t;if(pc(seen)!=n-1)continue;
  auto m=mats(h,n-1);keys<<s<<" "<<v<<"\n";out.write((char*)m.data(),sizeof(m));
 }}if(n<16)grow(base,n);}
}
'''
print("reusable census-generator zlib85",base64.b85encode(zlib.compress(lib.encode(),9)).decode(),flush=True)
fs=[("GFwaKK",0),("I@OZCMgs?",0),("IsLR?CDAW",0),
    ("O]ooOC@?OG?B?J?C?CGCB",5),("IFGaIQEaO",0),
    ("MFwaK?@?gH?@?D?P_",0),("G@Umf?",0)]
with tempfile.TemporaryDirectory(prefix="port-dominance-") as tmp:
    p=Path(tmp);(p/"g.cpp").write_text(lib)
    subprocess.run(["g++","-O3","-std=c++17","g.cpp","-o","g"],cwd=p,check=True)
    subprocess.run(["./g"],cwd=p,check=True,timeout=140)
    keys=[(s,int(v)) for s,v in (line.split() for line in (p/"keys").read_text().splitlines())]
    a=np.fromfile(p/"mats",dtype=np.uint32).reshape(-1,6,48)
    assert len(keys)==len(a)==50582
    flat=a.reshape(-1,48);uni,inv,cnts=np.unique(flat,axis=0,return_inverse=True,return_counts=True)
    inv=inv.reshape(-1,6);idx={k:i for i,k in enumerate(keys)}
    templates=np.unique(np.concatenate([a[idx[f]] for f in fs]),axis=0)
    print("oriented deletion choices",len(flat),"distinct restriction tables",len(uni),"seed templates",len(templates),flush=True)
    assert len(templates)==17
    def dominated(pool):
        ans=np.zeros(len(uni),bool)
        for r in pool:ans|=~np.any(r&~uni,axis=1)
        return ans
    keep=dominated(templates)
    print("already dominated table types",keep.sum(),"oriented choices",int(cnts[keep].sum()),
          "roots covered for all six orientations",np.all(keep[inv],axis=1).sum(),flush=True)
    for n in range(6,17,2):
        ix=np.array([ord(s[0])-63==n for s,v in keys])
        print(n,"covered oriented / all",int(keep[inv[ix]].sum()),int(6*ix.sum()),flush=True)
    # Choose increasingly comprehensive low-impact additions by coverage gain.
    # Their expanded family is NOT certified until the pentagon test is rerun.
    rng=np.random.default_rng(9075)
    sz=np.unpackbits(uni.view(np.uint8),axis=1).sum(axis=1)
    for step in range(18):
        uns=np.flatnonzero(~keep)
        if not len(uns):break
        sample=np.unique(np.concatenate((uns[np.argsort(sz[uns])[:60]],rng.choice(uns,min(len(uns),120),replace=False))))
        best=None
        for j in sample:
            d=~np.any(uni[j]&~uni[uns],axis=1)
            score=int(cnts[uns[d]].sum())
            if best is None or score>best[0]:best=(score,j,d)
        score,j,d=best;keep[uns[d]]=True
        gi,pi=np.argwhere(inv==j)[0]
        print("addition",step,keys[gi],int(pi),"bit size",int(sz[j]),"new oriented choices",score,
              "uncovered",int(cnts[~keep].sum()),flush=True)
```
