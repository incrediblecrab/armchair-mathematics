```python
import os, subprocess, tempfile, time
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
import numpy as np

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
int pc(int a){return __builtin_popcount(unsigned(a));}
int lo(int a){return __builtin_ctz(unsigned(a));}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ull;a^=a>>27;a*=0x94d049bb133111ebull;return a^(a>>31);}
struct Space{
    int n;
    V big;
    short cl[11][11]{};
    array<U,11> color{};
    U key;
    Space(int N,const V& B,bool mark):n(N),big(B){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j) cl[i][j]=(1<<i)|(1<<j);
        for(int l:big)for(int a=l;a;a&=a-1)for(int b=l;b;b&=b-1)
            if(lo(a)!=lo(b)) cl[lo(a)][lo(b)]=l;
        if(mark) color[n-1]=1;
        for(int it=0;it<2;++it){
            array<U,11> c{};
            for(int l:big){
                U s=11995408973635179863ull*pc(l);
                for(int a=l;a;a&=a-1)s+=mix(color[lo(a)]+1);
                s=mix(s);
                for(int a=l;a;a&=a-1)c[lo(a)]+=s;
            }
            for(int i=0;i<n;++i)color[i]=mix(color[i]+71)+mix(c[i]);
        }
        key=0;for(int i=0;i<n;++i)key+=mix(color[i]);
    }
    bool iso(const Space& o)const{
        if(big.size()!=o.big.size())return false;
        int dom[11]{},ord[11]{},to[11]{};
        for(int i=0;i<n;++i){
            for(int j=0;j<n;++j)if(color[i]==o.color[j])dom[i]|=1<<j;
            if(!dom[i])return false;
            ord[i]=i;
        }
        sort(ord,ord+n,[&](int a,int b){return pc(dom[a])<pc(dom[b]);});
        auto rec=[&](auto&& rec,int q,int used)->bool{
            if(q==n)return true;
            int x=ord[q];
            for(int a=dom[x]&~used;a;a&=a-1){
                int y=lo(a);bool ok=true;
                for(int j=0;j<q&&ok;++j){
                    int t=ord[j],u=to[t],l=cl[x][t],r=o.cl[y][u];
                    if(pc(l)!=pc(r)){ok=false;break;}
                    for(int h=0;h<j;++h)if(((l>>ord[h])&1)!=((r>>to[ord[h]])&1)){ok=false;break;}
                }
                if(ok){to[x]=y;if(rec(rec,q+1,used|(1<<y)))return true;}
            }
            return false;
        };
        return rec(rec,0,0);
    }
};
using Table=unordered_map<U,vector<Space>>;
bool add(Table& tab,Space s){
    auto &bucket=tab[s.key];
    for(auto &t:bucket)if(s.iso(t))return false;
    bucket.push_back(move(s));return true;
}
V lines(const Space &s){
    V out;
    for(int i=0;i<s.n;++i)for(int j=0;j<i;++j){
        int l=s.cl[i][j];
        if(lo(l)==j&&lo(l&(l-1))==i)out.push_back(l);
    }
    return out;
}
// Add a new point by selecting exactly the old secants on which it lies.
template<class F> void extend(const V& L,F call){
    V selected;
    auto rec=[&](auto&& rec,int j,int used)->void{
        call(selected,used);
        for(;j<(int)L.size();++j)if(!(used&L[j])){
            selected.push_back(L[j]);rec(rec,j+1,used|L[j]);selected.pop_back();
        }
    };
    rec(rec,0,0);
}
V enlarged(const Space &s,const V& G){
    V v;
    for(int l:s.big)if(find(G.begin(),G.end(),l)==G.end())v.push_back(l);
    for(int l:G)v.push_back(l|(1<<s.n));
    return v;
}
int main(){
    vector<Space> mats{Space(2,{},false)};
    for(int n=2;n<=10;++n){
        fprintf(stderr,"unmarked n=%d count=%zu\n",n,mats.size());
        if(n>=8){
            int m=18-n;
            for(auto &s:mats){
                V L=lines(s);
                if(int(L.size())<m)continue;
                int high=0;bool bad=false;
                for(int i=0;i<n;++i){
                    int d=0;for(int l:L)d+=bool(l&(1<<i));
                    if(d>m-1)bad=true;
                    if(d==m-1)high|=1<<i;
                }
                if(bad)continue;
                Table marked;
                extend(L,[&](const V& G,int used){
                    if((high&~used)||L.size()-G.size()<(unsigned)m)return;
                    // With no marked line a degree of m-1 cannot be lowered.
                    Space t(n+1,enlarged(s,G),true);
                    if(!add(marked,move(t)))return;
                    printf("%d %zu",n,G.size());
                    for(int g:G)printf(" %d",g);
                    printf(" %zu",s.big.size());for(int g:s.big)printf(" %d",g);
                    puts("");
                });
            }
        }
        if(n==10)break;
        Table next;
        for(auto &s:mats){
            V L=lines(s);
            extend(L,[&](const V& g,int){add(next,Space(n+1,enlarged(s,g),false));});
        }
        mats.clear();for(auto &kv:next)for(auto &s:kv.second)mats.push_back(move(s));
    }
}
'''
def skeletons():
    with tempfile.TemporaryDirectory() as d:
        path=os.path.join(d,'s.cpp')
        with open(path,'w') as f: f.write(src)
        exe=os.path.join(d,'s')
        subprocess.run(['g++','-std=c++17','-O3',path,'-o',exe],check=True)
        with subprocess.Popen([exe],stdout=subprocess.PIPE,text=True) as p:
            for row in p.stdout:
                n,k,*v=map(int,row.split())
                G=tuple(v[:k]); L=tuple(v[k+1:])
                assert len(L)==v[k]
                yield n,G,L
            assert p.wait()==0

def shape(n,G,L):
    P=[0]*n
    P[0]=n-sum(x.bit_count() for x in G)
    for x in G: P[x.bit_count()-1]+=1
    Q=[0]*n
    d=[n-1]*n
    for l in L:
        k=l.bit_count()
        if l not in G: Q[k-1]+=1
        for i in range(n):
            if l>>i&1: d[i]-=k-2
    for g in G:
        for i in range(n):
            if g>>i&1:d[i]-=1
    Q[1]=comb(n,2)-sum(comb(k,2)*(p+q) for k,(p,q) in enumerate(zip(P,Q),1))
    assert sum(d)==sum(k*q for k,q in enumerate(Q,1))
    return tuple(P+Q),tuple(sorted(d))

D={n:defaultdict(Counter) for n in (8,9,10)}
for n,G,L in skeletons():
    u,d=shape(n,G,L)
    D[n][u][d]+=1
for n,tab in D.items():
    print("actual marked skeletons filtered only by degrees and #owners",n,
          sum(sum(v.values()) for v in tab.values()),"profiles",len(tab),flush=True)

def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def draws(n,k,x):
    return [(i,C(k,i)*C(n-k,x-i)) for i in range(max(0,x+k-n),min(k,x)+1)]
@lru_cache(None)
def line(a,b,x,y,k,l,z,h):
    def f(t):
        if t<2:return 0
        if not h:return 3-t
        return 4 if t==2 else 3 if t==3 else -4*max(0,t-4)
    return sum(u*v*f(i+j+z) for i,u in draws(a,k,x) for j,v in draws(b,l,y))
def parts(A,n,m,x,y,z,h):
    o=line(n,m,x,y,1,1,0,h)
    return A@np.array([line(n,m,x,y,k,0,z,h) for k in range(1,n+1)]+
                      [line(n,m,x,y,k,1,0,h)-k*o for k in range(1,n+1)])
@lru_cache(None)
def pack(caps,large,twos):
    if sum(c for c,t in caps)<sum(large)+2*twos or sum(t for c,t in caps)>len(large)+twos:return False
    if not large:return all(c>=2 or not t for c,t in caps) and twos<=sum(c//2 for c,t in caps)
    k,*rem=large
    return any(pack(tuple(sorted(caps[:i]+caps[i+1:]+((c-k,False),))),tuple(rem),twos)
               for i,(c,t) in enumerate(caps) if c>=k and (not i or caps[i-1]!=caps[i]))
@lru_cache(None)
def fits(ds,Q):
    m=len(Q)
    return pack(tuple(sorted((m-d,True) for d in ds)),
                tuple(k for k in range(m,2,-1) for _ in range(Q[k-1])),Q[1])
def check(a,b):
    AA=sorted(D[a]);BB=sorted(D[b])
    A=np.array(AA,dtype=np.int64);B=np.array(BB,dtype=np.int64)
    def data(T,n):
        k=np.arange(1,n+1)
        return T[:,n:]@k,((T[:,:n]>0)*k).max(axis=1),((T[:,n:]>0)*k).max(axis=1)
    u,pa,qa=data(A,a);v,pb,qb=data(B,b)
    ok=(u[:,None]+v<=a*b)&((pa[:,None]>1)|(pb>1))
    if a==b:ok=np.triu(ok)
    I,J=np.nonzero(ok)
    for h in (0,1):
        for x,y,z in sorted(((x,y,z) for x in range(a+1) for y in range(b+1) for z in range(2)
                              if x+y+z>=(5 if h else 3)),key=sum,reverse=True):
            cap=x+y+z-(3 if h else 1)
            ea=(np.minimum(pa,x)+z<=cap)&(np.minimum(qa,x)+min(y,1)<=cap)
            eb=(np.minimum(pb,y)+z<=cap)&(np.minimum(qb,y)+min(x,1)<=cap)
            rhs=(4*(x+y+z) if h else 3)*C(a,x)*C(b,y)-a*b*line(a,b,x,y,1,1,0,h)
            keep=~(ea[I]&eb[J])|(parts(A,a,b,x,y,z,h)[I]+parts(B,b,a,y,x,z,h)[J]>=rhs)
            I,J=I[keep],J[keep]
        print((a,b),"actual profile pairs after",("H" if h else "M"),len(I),flush=True)
    total=profiles=0
    byp=Counter()
    for i,j in zip(I,J):
        r,s=AA[i],BB[j]
        nr=sum(num for ds,num in D[a][r].items() if fits(ds,s[b:]))
        nb=sum(num for ds,num in D[b][s].items() if fits(ds,r[a:]))
        mult=nr*nb if a!=b or i!=j else nr*(nr+1)//2
        if mult:
            profiles+=1;total+=mult
            byp[(max(pa[i],pb[j]),max(qa[i],qb[j]))]+=mult
    print((a,b),"degree/packing feasible actual profile pairs",profiles,
          "marked skeleton pairs",total,"by (largest p-group,largest off-p same-color secant)",
          sorted(byp.items()),flush=True)
for a,b in [(8,10),(9,9)]:check(a,b)
```
