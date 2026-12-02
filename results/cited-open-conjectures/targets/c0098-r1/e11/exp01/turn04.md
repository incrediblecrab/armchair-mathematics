```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess, time

p = 41
iv = [0]+[pow(i,-1,p) for i in range(1,p)]
def axes(k):
    for tail in combinations([x for x in range(p) if x!=1],k-2):
        x=(-1-sum(tail))%p
        if x==1 or x<=tail[-1]: continue
        A=(1,)+tail+(x,)
        m=sum(1<<a for a in A)
        imgs=[(sum(1<<(a*iv[b]%p) for a in A),iv[b]) for b in A if b]
        if min(z for z,s in imgs)==m:
            yield m,sum(1<<s for z,s in imgs if z==m)

src=r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int p=41,T=1640;
constexpr U all=(1ULL<<p)-1;
int k,lim,iv[p],xx[T],yy[T],axis[10],nAxis,score[T],best,core[42],win[42];
U ax,stab,need[T];
uint16_t rel[T][T];
uint8_t sl[T][T],axsl[T][10];
struct V{int id; U m;};
vector<V> pool[42];
inline int pc(U x){return __builtin_popcountll(x);}
inline U bit(int x){return 1ULL<<x;}
inline U sb(int s){return s==41?0:bit(s);}
inline bool legal(int u,int n){
    uint8_t c[42]={};
    for(int j=0;j<k;j++) c[axsl[u][j]]=1;
    for(int j=0;j<n;j++) if(++c[sl[u][core[j]]]>=k)return false;
    return true;
}
void dfs(int n,int top){
    if(n>best){best=n;copy(core,core+n,win);}
    auto &v=pool[n];int N=(int)v.size();
    for(int i=0;n+N-i>best && i<N;i++){
        int a=v[i].id;
        if(!legal(a,n))continue;
        core[n]=a;
        auto &w=pool[n+1];w.clear();
        for(int j=i+1;j<N;j++){
            int b=v[j].id;
            if(score[rel[a][b]]>top)continue;
            U m=v[i].m|v[j].m|sb(sl[a][b]);
            if(pc(m)<=lim)w.push_back({b,m});
        }
        if(n+1+(int)w.size()>best)dfs(n+1,top);
    }
}
int main(){
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)iv[i]=j;
    for(int a=0;a<T;a++){xx[a]=a%p;yy[a]=a/p+1;}
    for(int a=0;a<T;a++)for(int b=0;b<T;b++){
        int t=yy[b]*iv[yy[a]]%p;
        rel[a][b]=(t-1)*p+(xx[b]+p*p-xx[a]*t)%p;
        int h=(yy[b]+p-yy[a])%p;
        sl[a][b]=h?(xx[b]+p-xx[a])*iv[h]%p:p;
    }
    while(cin>>ax>>stab>>lim){
        k=0;for(int a=0;a<p;a++)if(ax&bit(a))axis[k++]=a;
        U base=0;for(int j=0;j<k;j++)base|=bit((p-axis[j])%p);
        vector<int> roots,ids;
        for(int a=0;a<T;a++){
            U m=base|sb(sl[0][a]);
            for(int j=0;j<k;j++){
                int s=(xx[a]+p-axis[j])*iv[yy[a]]%p;
                axsl[a][j]=s;m|=bit(s);
            }
            need[a]=m;
            // Under marking the other endpoint as anchor and under *all*
            // multipliers stabilizing this centered axis, pick the least ID.
            int can=T;
            for(U f=stab;f;f&=f-1){
                int s=__builtin_ctzll(f);
                int x=s*xx[a]%p,y=yy[a],t=iv[y];
                can=min(can,(y-1)*p+x);
                can=min(can,(t-1)*p+(p-x)*t%p);
            }
            score[a]=(pc(m)*2+(yy[a]==1))*T+can;
            if(a && pc(m)<=lim){ids.push_back(a);if(a==can)roots.push_back(a);}
        }
        sort(roots.begin(),roots.end(),[](int a,int b){return score[a]>score[b];});
        best=1;core[0]=win[0]=0;
        for(int a:roots){
            core[1]=a;auto &v=pool[2];v.clear();
            for(int b:ids){
                if(b==a || score[b]>score[a] || score[rel[a][b]]>score[a])continue;
                U m=need[a]|need[b]|sb(sl[a][b]);
                if(pc(m)<=lim)v.push_back({b,m});
            }
            if(2+(int)v.size()<=best)continue;
            sort(v.begin(),v.end(),[](V a,V b){return pc(a.m)<pc(b.m);});
            dfs(2,score[a]);
        }
        cout<<ax<<" "<<best;for(int j=0;j<best;j++)cout<<" "<<win[j];cout<<"\n";
    }
}
"""

def budgets(r,left,lo):
    if not r:
        yield ()
    else:
        for d in range(lo,left//r+1):
            for tail in budgets(r-1,left-d,d): yield (d,)+tail

@lru_cache(None)
def ext(E,w,F):
    return max(min(h*w,E-h*(F-1)) for h in range(E+1))

def enough(D,C,k):
    if min(C)<1 or sum(C)<41-k: return False
    y=sorted((d+c for c,d in zip(C,D)),reverse=True)
    s=min(y[1],(40+k)//2)
    return min(y[0],40+k-s)+sum(min(s,x) for x in y[1:])>=41-k+sum(D)

@lru_cache(maxsize=400000)
def ok(k,D,C):
    r=len(D); E=40-sum(D)
    width=[min(k,d-k+1) for d in D]
    C=[min(u,40-k-d,(k-1)*d,E+(r-2)*w) for d,u,w in zip(D,C,width)]
    if not enough(D,C,k): return False
    for j in range(r):
        if j and D[j]==D[j-1]:continue
        for F in range(1,min(width[j],C[j])+1):
            cc=[]
            for i in range(r):
                w=min(width[i],F)
                upper=((r-2)*w+E if i==j else
                       sum(min(w,D[l]-F+1) for l in range(r) if l!=i and l!=j)
                       +ext(E,w,F))
                cc.append(min(C[i],upper))
            if enough(D,cc,k):return True
    return False

def viable(k,D,sig):
    return ok(k,D,tuple(sig[d-k] if d-k<len(sig) else 41 for d in D))

def validate(m,ids,k,d):
    S=[(x,0) for x in range(p) if (m>>x)&1]+[(u%41,1+u//41) for u in ids]
    assert len(set(S))==len(S)==k+len(ids)
    slopes=set()
    for x,a in S:
        C=Counter((y-x)*iv[(b-a)%p]%p if a!=b else p
                  for y,b in S if (x,a)!=(y,b))
        assert max(C.values())<k
        slopes.update(C)
    assert len(slopes)<=d+1

def pareto(S):
    return [s for s in sorted(S) if not any(t!=s and all(x<=y for x,y in zip(s,t))
                                             for t in S)]

deadline=time.monotonic()+274
with TemporaryDirectory(dir=".") as td:
    path=Path(td).resolve()
    (path/"cap.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","-march=native",
                    str(path/"cap.cpp"),"-o",str(path/"cap")],check=True)
    def run(rows,timeout):
        text="".join(f"{m} {st} {d}\n" for m,st,d in rows)
        cp=subprocess.run([str(path/"cap")],input=text,text=True,capture_output=True,
                          timeout=timeout,check=True)
        ans=[]
        for row,line in zip(rows,cp.stdout.splitlines(),strict=True):
            m,n,*ids=map(int,line.split())
            assert m==row[0] and n==len(ids)
            ans.append((n,ids))
        return ans

    cats={}; active={}; witnesses={}; stabs={}
    expected={3:7,4:67,5:463,6:2771}
    previous={
        3:[(2,2,4,4,6,6,8)],
        4:[(1,2,3,5,5,7),(1,4,4,4,5,8)],
        5:[(1,5,5,5,5),(4,4,4,4,8)],
        6:[(1,2,2,6),(5,5,5,5)]}
    for k in range(3,7):
        G=dict(axes(k));stabs.update({(k,m):s for m,s in G.items()})
        assert len(G)==expected[k]
        rows=[(m,st,d) for m,st in G.items() for d in range(k,10)]
        rec=run(rows,40)
        cat={m:[] for m in G}
        for (m,st,d),(n,W) in zip(rows,rec):
            cat[m].append(n);witnesses[k,m,d]=W
        cat={m:tuple(s) for m,s in cat.items()}
        assert pareto(set(cat.values()))==previous[k]
        DD=[D for r in range(3,40//k+1) for D in budgets(r,40,k)
            if any(viable(k,D,s) for s in previous[k])]
        bysig={s:[D for D in DD if viable(k,D,s)] for s in set(cat.values())}
        cats[k]={m:s for m,s in cat.items() if bysig[s]}
        active[k]=sorted(set(D for ds in bysig.values() for D in ds))
        print("reproduced through 9:",k,len(cats[k]),"eligible axes;",
              len(active[k]),"budgets",flush=True)

    for d in range(10,21):
        for k in (6,5,4,3):
            if time.monotonic()+2>deadline or not active[k]:continue
            base=cats[k]
            # Limit only applies to a whole axis; missing entries are upper
            # bounded by 41, never filled with the last attained capacity.
            rows=[(m,stabs[k,m],d) for m,s in base.items()
                  if len(s)==d-k and any(D[-1]>=d and viable(k,D,s) for D in active[k])]
            if not rows:continue
            start=time.monotonic()
            try:
                rec=run(rows,min(46 if d<12 else 30,deadline-start))
            except subprocess.TimeoutExpired:
                print("incomplete higher column, NOT used",k,d,len(rows),"axes",flush=True)
                continue
            for (m,st,_),(n,W) in zip(rows,rec):
                validate(m,W,k,d)
                assert n>=base[m][-1]
                base[m]=base[m]+(n,)
                witnesses[k,m,d]=W
            sigs=set(base.values())
            bysig={s:[D for D in active[k] if viable(k,D,s)] for s in sigs}
            active[k]=sorted(set(D for ds in bysig.values() for D in ds))
            cats[k]={m:s for m,s in base.items() if bysig[s]}
            print("new column",k,d,"computed",len(rows),"remaining axes",len(cats[k]),
                  "budget counts by largest d",sorted(Counter(D[-1] for D in active[k]).items()),
                  "seconds",round(time.monotonic()-start,2),flush=True)
            if len(cats[k])<=15 and active[k]:
                print("active masks and capacities",k,sorted(cats[k].items()),flush=True)
        if time.monotonic()+2>deadline or not any(active.values()):break
    for k in range(3,7):
        print("end",k,"budgets",len(active[k]),"explicit if <=25",
              active[k] if len(active[k])<=25 else "not listed",flush=True)
```
