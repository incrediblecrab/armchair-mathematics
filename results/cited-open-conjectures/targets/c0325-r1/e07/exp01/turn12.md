```python
from math import comb
from functools import lru_cache
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, subprocess
import numpy as np

# Eliminate the "every sample is eligible" loss: correct the incidence
# scores for the exact number of samples having an exceptional long line.
# Also credit the extra slack forced by a long line in eligible samples.
# Two h-lines cannot coexist if 2h-1>N, so these corrections add linearly.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def hist(ws,t):
    if not ws:
        if not t:yield ()
        return
    w=ws[-1]
    for j in range(t//w+1):
        for v in hist(ws[:-1],t-j*w):yield v+(j,)

def profiles(n,m):
    out=[]
    for p in hist(tuple(range(1,n+1)),n):
        rem=C(n,2)-sum(C(k,2)*u for k,u in enumerate(p,1))
        for q in hist(tuple(C(k,2) for k in range(2,n+1)),rem):
            if sum(q)>=m:out.append(p+(0,)+q)
    return np.array(out,dtype=np.int64)

@lru_cache(None)
def draws(n,k,x):
    return tuple((j,C(k,j)*C(n-k,x-j)) for j in range(max(0,x+k-n),min(k,x)+1))

def basic(f,k):
    if k<2:return 0
    if f=='M':return 3-k
    if f=='H':return 4 if k==2 else 3 if k==3 else -4*max(k-4,0)
    if f=='S':return 2 if k==2 else 3 if k==3 else 15-4*k
    if f=='L':return 3*k*k
    if f=='K':return int(k==2)
    raise ValueError(f)

def bound(f,N):
    return {'M':3,'H':4*N,'S':16,'L':4*N*N,'K':(3*N+6)//7}[f]

def eligible(f,N,h):
    return h<={'M':N-1,'H':N-3,'S':N-4,'L':2*N//3,'K':N-1}[f]

# Generate both the actual marked skeletons and the unmarked small-space
# profiles required for the exact exterior-pair accounting below.
cpp=r'''
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint64_t;
int pc(int s){return __builtin_popcount((unsigned)s);}
int lo(int s){return __builtin_ctz((unsigned)s);}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ull;a^=a>>27;a*=0x94d049bb133111ebull;return a^(a>>31);}
struct Space{
 int n;V big;short cl[11][11]{};U c[11]{},key=0;
 Space(int N,V B,bool mark):n(N),big(move(B)){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)cl[i][j]=(1<<i)|(1<<j);
  for(int l:big)for(int a=l;a;a&=a-1)for(int b=l;b;b&=b-1)if(lo(a)!=lo(b))cl[lo(a)][lo(b)]=l;
  if(mark)c[n-1]=1;
  for(int t=0;t<2;t++){U d[11]{};
   for(int l:big){U v=pc(l);for(int a=l;a;a&=a-1)v+=mix(c[lo(a)]+1);
    for(int a=l;a;a&=a-1)d[lo(a)]+=mix(v);}
   for(int i=0;i<n;i++)c[i]=mix(c[i]+71)+mix(d[i]);}
  for(int i=0;i<n;i++)key+=mix(c[i]);
 }
 bool iso(const Space&o)const{
  int dom[11]{},ix[11],f[11];
  for(int i=0;i<n;i++){ix[i]=i;for(int j=0;j<n;j++)if(c[i]==o.c[j])dom[i]|=1<<j;if(!dom[i])return false;}
  sort(ix,ix+n,[&](int a,int b){return pc(dom[a])<pc(dom[b]);});
  auto rec=[&](auto&&self,int k,int used)->bool{
   if(k==n)return true;int x=ix[k];
   for(int a=dom[x]&~used;a;a&=a-1){int y=lo(a);bool ok=true;
    for(int j=0;j<k&&ok;j++){int u=ix[j],v=f[u],l=cl[x][u],r=o.cl[y][v];
     if(pc(l)!=pc(r)){ok=false;break;}
     for(int h=0;h<j;h++)if(((l>>ix[h])&1)!=((r>>f[ix[h]])&1)){ok=false;break;}}
    if(ok){f[x]=y;if(self(self,k+1,used|(1<<y)))return true;}
   }return false;
  };return rec(rec,0,0);
 }
};
using Tab=unordered_map<U,vector<Space>>;
bool add(Tab&t,Space s){auto& b=t[s.key];for(auto&o:b)if(s.iso(o))return false;b.push_back(move(s));return true;}
int main(){
 vector<Space> cur{Space(2,{},false)};
 for(int n=2;n<=10;n++){
  Tab next;
  for(auto&s:cur){
   V L;int hi=0,deg[11]{};bool viable=true;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){
    int l=s.cl[i][j];if(lo(l)==j&&lo(l&(l-1))==i)L.push_back(l);}
   if(n<=8){printf("U %d",n);for(int l:L)printf(" %d",pc(l));puts("");}
   for(int l:L)for(int a=l;a;a&=a-1)deg[lo(a)]++;
   for(int i=0;i<n;i++){if(deg[i]>17-n)viable=false;if(deg[i]==17-n)hi|=1<<i;}
   Tab marked;V g;
   auto rec=[&](auto&&self,int from,int used)->void{
    bool mark=n>=8&&viable&&!(hi&~used)&&int(L.size()-g.size())>=18-n;
    if(n<10||mark){
     V v;for(int l:s.big)if(find(g.begin(),g.end(),l)==g.end())v.push_back(l);
     for(int l:g)v.push_back(l|(1<<n));
     if(n<10)add(next,Space(n+1,v,false));
     if(mark&&add(marked,Space(n+1,v,true))){
      int p[11]{},q[11]{};p[1]=n-pc(used);
      for(int l:g)p[pc(l)]++;
      for(int l:L)q[pc(l)]++;for(int l:g)q[pc(l)]--;
      printf("T %d",n);for(int k=1;k<=n;k++)printf(" %d",p[k]);for(int k=1;k<=n;k++)printf(" %d",q[k]);
      V ds;for(int i=0;i<n;i++)ds.push_back(deg[i]-((used>>i)&1));sort(ds.begin(),ds.end());
      for(int x:ds)printf(" %d",x);puts("");
     }
    }
    for(int j=from;j<(int)L.size();j++)if(!(used&L[j])){g.push_back(L[j]);self(self,j+1,used|L[j]);g.pop_back();}
   };
   if(n<10||viable)rec(rec,0,0);
  }
  cur.clear();for(auto&kv:next)for(auto&s:kv.second)cur.push_back(move(s));
 }
}
'''
sm={n:set() for n in range(9)};sm[0].add(());sm[1].add(())
db={n:defaultdict(Counter) for n in (8,9,10)}
with tempfile.TemporaryDirectory() as d:
    src=Path(d)/'q.cpp';exe=Path(d)/'q'
    src.write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    with subprocess.Popen([str(exe)],stdout=subprocess.PIPE,text=True) as proc:
        for row in proc.stdout:
            label,ns,*ws=row.split();n=int(ns);v=tuple(map(int,ws))
            if label=='U':sm[n].add(tuple(sorted(v)))
            else:db[n][v[:2*n]][v[2*n:]]+=1
        assert proc.wait()==0
assert [sum(sum(ds.values()) for ds in db[n].values()) for n in (8,9,10)]==[2014,41206,507809]

@lru_cache(None)
def corrected(N,f):
    w=[basic(f,k) for k in range(N+1)]
    c=bound(f,N)
    for h in range(2,N+1):
        if 2*h-1<=N:
            assert eligible(f,N,h)
            continue
        d=N-h
        # Begin with h*d ordinary pairs from the heavy line to outsiders.
        # Each line of s outsiders either misses the marked h points or
        # meets one, replacing s ordinary lines by a line of size s+1.
        lb=min(basic(f,h)+h*d*basic(f,2)+sum(min(basic(f,k),basic(f,k+1)-k*basic(f,2))
                                                for k in t) for t in sm[d])
        if eligible(f,N,h):lb=max(c,lb)
        w[h]-=lb-c
    return tuple(w)

@lru_cache(None)
def coeff(a,b,x,y,z,w):
    def line(k,l,h):
        return sum(u*v*w[i+j+h] for i,u in draws(a,k,x) for j,v in draws(b,l,y))
    o=line(1,1,0)
    return np.array([line(k,0,z) for k in range(1,a+1)]+
                    [line(k,1,0)-k*o for k in range(1,a+1)],dtype=np.int64),o

def stat(A):
    n=A.shape[1]//2;k=np.arange(1,n+1)
    return A[:,n:]@k,((A[:,:n]>0)*k).max(axis=1),((A[:,n:]>0)*k).max(axis=1)
@lru_cache(None)
def pack(cs,ls):
    if sum(c for c,t in cs)<sum(ls) or sum(t for c,t in cs)>len(ls):return False
    if not ls:return True
    k=ls[0]
    if k==2:return all(not t or c>=2 for c,t in cs) and len(ls)<=sum(c//2 for c,t in cs)
    return any(pack(tuple(sorted(cs[:i]+cs[i+1:]+((c-k,0),))),ls[1:])
               for i,(c,t) in enumerate(cs) if c>=k and (not i or cs[i-1]!=(c,t)))
@lru_cache(None)
def multiplicity(n,P,Q):
    m=len(Q)//2;ls=tuple(k for k in range(m,1,-1) for _ in range(Q[m+k-1]))
    return sum(v for ds,v in db[n].get(P,{}).items() if pack(tuple(sorted((m-d,1) for d in ds)),ls))

def run(a,b):
    A=profiles(a,b);B=A if a==b else profiles(b,a)
    u,pa,qa=stat(A);v,pb,qb=stat(B)
    ok=(u[:,None]+v<=a*b)&((pa[:,None]>1)|(pb>1))
    if a==b:ok=np.triu(ok)
    I,J=np.nonzero(ok)
    AA=list(map(tuple,A.tolist()));BB=list(map(tuple,B.tolist()))
    samples=sorted(((x,y,z) for x in range(a+1) for y in range(b+1) for z in range(2)
                    if x+y+z>=3),key=sum,reverse=True)
    def report(stage):
        if a==7:
            print((a,b),stage,'integer profiles',len(I),flush=True);return
        joint=tot=nos=0
        for i,j in zip(I,J):
            r,s=AA[i],BB[j]
            nr=multiplicity(a,r,s);nb=multiplicity(b,s,r)
            m=nr*nb if a!=b or i!=j else nr*(nr+1)//2
            joint+=bool(m);tot+=m
            if a!=b or max(pa[i],pb[j])<7:nos+=m
        print((a,b),stage,'integer profiles',len(I),'actual packed profile/skeleton pairs',
              joint,tot,'not in excluded seven-on-p case',nos,flush=True)
    for stage,fs in [('baseline','MH'),('corrected MH','MH'),('corrected other','SLK')]:
        for f in fs:
            for x,y,z in samples:
                N=x+y+z
                if N<dict(M=3,H=6,S=8,L=3,K=3)[f] and stage!='baseline':continue
                if stage=='baseline':
                    lim=N-(1 if f=='M' else 3)
                    if lim<2:continue
                    ea=(np.minimum(pa,x)+z<=lim)&(np.minimum(qa,x)+min(y,1)<=lim)
                    eb=(np.minimum(pb,y)+z<=lim)&(np.minimum(qb,y)+min(x,1)<=lim)
                    eligible_mask=ea[I]&eb[J]
                    w=tuple(basic(f,k) for k in range(N+1))
                else:
                    eligible_mask=True
                    w=corrected(N,f)
                wa,o=coeff(a,b,x,y,z,w);wb,oo=coeff(b,a,y,x,z,w)
                assert o==oo
                cutoff=bound(f,N)*C(a,x)*C(b,y)-a*b*o
                keep=(np.logical_not(eligible_mask))|((A@wa)[I]+(B@wb)[J]>=cutoff)
                I,J=I[keep],J[keep]
        report(stage)
    coeff.cache_clear()
for a,b in [(7,11),(8,10),(9,9)]:run(a,b)
```
