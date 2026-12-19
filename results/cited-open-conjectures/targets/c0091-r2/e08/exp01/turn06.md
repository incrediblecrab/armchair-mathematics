```python
import itertools as it
import subprocess, tempfile
from pathlib import Path
from functools import lru_cache

def words(s=()):
    if len(s)==6:
        yield s
        return
    for v in range(max(s,default=-1)+2):
        if not (len(s)%2 and v==s[-1]):
            yield from words(s+(v,))

def canon(s):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in s)

S=tuple(words())
I={s:i for i,s in enumerate(S)}
P=list(it.permutations(range(3)))
maps=[[I[canon(tuple(s[2*i+(j^r)] for i in p for j in (0,1)))] for s in S]
      for p in P for r in (0,1)]
@lru_cache(None)
def tf(a,t):
    return sum(1<<j for i,j in enumerate(maps[t]) if a>>i&1)
def orbit(a):
    return {tf(a,t) for t in range(0,12,2)}
def mins(masks):
    out=[]
    for a in sorted(set(masks),key=lambda a:(a.bit_count(),a)):
        if not any((a&b)==b for b in out): out.append(a)
    return out

raw="""300180603000000 38e1c701f8f00000 1400a00300306d9eb 1c00e007001837edff 1c00e007003837fc7c 14000a02d5035231c30 181438e0c300d8f66c7c 1c1c30e1c70178f7f46c 1c1c38e18501b007dbf3 1c1df8efc0703f0703f3 1dc03e01e87c05000000 1dc17d0bd85bc007dc78 1dc1bb6df377def00000 1dc1f80ff871c7c71c70 c0dd45ee383a3f06d868 c18170afb57bb7a00382 c1ddc6cc3f7e1d37ec5c d55dfdefe861fec00000 dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3 15dd9fb6db777deb00000 181ddc76e077e3f37fc7c"""
B=sorted(mins(set.union(*(orbit(int(h,16)) for h in raw.split()))))
print("Lower antichain:",len(B),"ordered;",len({min(orbit(a)) for a in B}),"up to ports",flush=True)
print("Antichain orbit representatives:",' '.join(f'{a:x}' for a in sorted({min(orbit(a)) for a in B})),flush=True)

# For each prescribed outer state, enumerate equality partitions of the six
# remaining ends. Each resulting rule is a simultaneous triangle witness.
cpp=r'''
#include <bits/stdc++.h>
using namespace std; using M=__uint128_t; using U=uint32_t;
M get(string s){M v=0;for(char c:s)v=v*16+(c<'a'?c-'0':c-'a'+10);return v;}
string hx(M x){string s;do{s+="0123456789abcdef"[int(x&15)];x>>=4;}while(x);reverse(s.begin(),s.end());return s;}
int pc(M v){return __builtin_popcountll(uint64_t(v))+__builtin_popcountll(uint64_t(v>>64));}
int revmap[87],id[46656],w[12],ns=0;
array<array<int,6>,87> st;
int code(int a,int b,int c,int d,int e,int f){
 int seen[12]={},n=0,z=0;
 for(int k:{a,b,c,d,e,f}){if(!seen[k])seen[k]=++n;z=6*z+seen[k]-1;}return z;
}
struct Rule{uint8_t a,b,c;};
vector<Rule> four[87],inf[87];
long long parts[2]{};
void rec(int i,int n,int ext){
 if(i==6){
  ext=ns++;id[code(w[0],w[1],w[2],w[3],w[4],w[5])]=ext;
  copy(w,w+6,st[ext].begin());
  return;
 }
 for(int j=0;j<=n;j++)if(!(i%2&&w[i-1]==j)){w[i]=j;rec(i+1,max(n,j+1),ext);}
}
void rules(int i,int n,int ext){
 if(i==12){
  // Seam variables 6,7 = A->B; 8,9 = B->C; 10,11 = C->A.
  Rule r{(uint8_t)id[code(w[0],w[1],w[11],w[10],w[6],w[7])],
         (uint8_t)id[code(w[2],w[3],w[7],w[6],w[8],w[9])],
         (uint8_t)id[code(w[4],w[5],w[9],w[8],w[10],w[11])]};
  inf[ext].push_back(r);parts[1]++;
  if(n<=4){four[ext].push_back(r);parts[0]++;}return;
 }
 for(int j=0;j<=n;j++)if(!(i%2&&w[i-1]==j)){w[i]=j;rules(i+1,max(n,j+1),ext);}
}
void init(){
 rec(0,0,-1);assert(ns==87);
 for(int e=0;e<87;e++){
  auto s=st[e];copy(s.begin(),s.end(),w);
  rules(6,1+*max_element(w,w+6),e);
  revmap[e]=id[code(s[1],s[0],s[3],s[2],s[5],s[4])];
 }
 cout<<"Globally consistent partitions of twelve ends: "<<parts[0]<<" four; "<<parts[1]<<" unrestricted\n";
}
M rev(M m){M y=0;for(int i=0;i<87;i++)if(m>>i&1)y|=M(1)<<revmap[i];return y;}
M compose(M a,M b,M c,vector<Rule>*lib){
 M m=0;for(int e=0;e<87;e++)for(auto r:lib[e])
 if((a>>r.a & b>>r.b & c>>r.c)&1){m|=M(1)<<e;break;}
 return m;
}
int main(){
 init();int n;cin>>n;vector<M>B(n);for(auto&x:B){string s;cin>>s;x=get(s);}
 // To avoid scanning each witness list repeatedly, index the pieces permitted
 // in the third position by two 64-bit words (at most 128 input pieces).
 assert(n<=128);array<M,87>inc{};for(int t=0;t<n;t++)for(int e=0;e<87;e++)if(B[t]>>e&1)inc[e]|=M(1)<<t;
 vector<M> outputs(n*n*n);M universe=n==128?~M(0):(M(1)<<n)-1;
 for(int e=0;e<87;e++)if(!four[e].empty()){
  M byAB[87][87]{};for(auto r:four[e])byAB[r.a][r.b]|=inc[r.c];
  for(int i=0;i<n;i++){
   M byB[87]{};for(int x=0;x<87;x++)if(B[i]>>x&1)for(int y=0;y<87;y++)byB[y]|=byAB[x][y];
   for(int j=0;j<n;j++){
    M ks=0;for(int y=0;y<87&&ks!=universe;y++)if(B[j]>>y&1)ks|=byB[y];
    for(int k=0;k<n;k++)if(ks>>k&1)outputs[(i*n+j)*n+k]|=M(1)<<e;
   }
  }
 }
 set<M> distinct(outputs.begin(),outputs.end());
 M common=~M(0);int minHits=88,maxHits=0,minCoverage=100000;
 for(M t:distinct){
  common&=t;int ndom=0;for(M b:B){int h=pc(t&rev(b));minHits=min(minHits,h);maxHits=max(maxHits,h);ndom+=!(b&~t);}
  minCoverage=min(minCoverage,ndom);
 }
 int kernelHits=88;for(M b:B)kernelHits=min(kernelHits,pc(common&rev(b)));
 cout<<"All "<<outputs.size()<<" products: "<<distinct.size()<<" masks; min/max joining states vs antichain "
     <<minHits<<"/"<<maxHits<<"; minimum contained antichain members "<<minCoverage<<"\n";
 cout<<"Intersection "<<hx(common)<<" ("<<pc(common)<<" states), minimum join hits vs antichain "<<kernelHits
     <<"; self-join hits "<<pc(common&rev(common))<<"\n";
 int jobs;cin>>jobs;while(jobs--){array<M,6>v;for(auto&x:v){string s;cin>>s;x=get(s);}
  cout<<"T "<<hx(compose(v[0],v[2],v[4],four))<<" "<<hx(compose(v[1],v[3],v[5],inf))<<"\n";
 }
}
'''
seeds={
 "K":(int("300180603000000",16),int("300180603000000",16)),
 "P":(int("14cd95b600701c0000000",16),int("154cd95b600701c0000000",16)),
 "B":(int("181438e0c300d8f66c7c",16),int("3c3c38e1c701f8fffc7c",16))}
jobs=[("KKK",(seeds["K"],)*3)]
for key in ("P","B"):
    for t in range(0,12,2):
        jobs.append((f"KK{key}/perm{P[t//2]}",(seeds["K"],seeds["K"],tuple(tf(m,t) for m in seeds[key]))))
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"check.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","check.cpp","-o","check"],cwd=p,check=True)
    data=[str(len(B))," ".join(format(a,"x") for a in B),str(len(jobs))]
    data+=[" ".join(format(x,"x") for v in parts for x in v) for name,parts in jobs]
    res=subprocess.run(["./check"],cwd=p,input="\n".join(data),text=True,capture_output=True,check=True).stdout.splitlines()
    print("\n".join(l for l in res if not l.startswith("T ")))
    seen=set()
    for (name,_),line in zip(jobs,(l for l in res if l.startswith("T ")),strict=True):
        _,a,b=line.split();a=int(a,16);b=int(b,16)
        assert not a&~b
        key=min((tf(a,t),tf(b,t)) for t in range(0,12,2))
        if key not in seen:
            seen.add(key);print("Exact triangle",9 if name=="KKK" else 11,name,
              "4/inf states",a.bit_count(),b.bit_count(),"ordered masks",f"{a:x}",f"{b:x}")
```

