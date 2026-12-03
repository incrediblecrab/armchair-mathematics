```python
import ctypes as ct
import itertools as it
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
import networkx as nx

# Self-contained: no files from earlier runs are needed.
def wshapes():
    for e,z,a,b,c in it.product(range(2), *(range(8) for _ in range(4))):
        if a>b or e+b+c>7 or e+a+b+2*c<2 or not 4<=z+a+b+c<=28:
            continue
        w=[e<<1,e]+[0]*z+[1]*a+[2]*b+[3]*c
        for j in range(2,len(w)):
            for i in range(2):
                if w[j]>>i&1: w[i]|=1<<j
        key=(e,z,a,b,c)
        covers=[]
        canonical=True
        for i,j in it.combinations(range(len(w)),2):
            mask=(1<<i)|(1<<j)
            if any(w[k]&~mask for k in range(len(w)) if k!=i and k!=j):
                continue
            counts=[0]*4
            for k in range(len(w)):
                if k!=i and k!=j:
                    counts[((w[k]>>i)&1)+2*((w[k]>>j)&1)]+=1
            if (w[i]>>j&1,counts[0],min(counts[1:3]),max(counts[1:3]),counts[3])<key:
                canonical=False
                break
            covers.append(mask)
        if not canonical: continue
        rows=sorted({r for m in covers for r in (0,m,m&-m,m^(m&-m))})
        if any(not x and (1<<j) not in rows for j,x in enumerate(w)): continue
        yield key,w,rows

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
using M=uint32_t;
using U=uint64_t;
static int pc(M x){return __builtin_popcount(x);}
static int ix(M x){return __builtin_ctz(x);}
static M bit(int i){return M(1)<<i;}
static M low(M x){return x&-x;}
static M pairbit(int i,int j){if(i<j) std::swap(i,j);return bit(i*(i-1)/2+j);}
static bool good[32768];
static M fixes[32768];
static U binom[32][32];

extern "C" void init(){
    int p[]={0,1,2,3,4,5};
    do{
        M avail=32767;
        for(int i=1;i<6;i++) avail^=pairbit(p[i-1],p[i]);
        for(M q=avail;;q=(q-1)&avail){good[q]=true;if(!q)break;}
    }while(std::next_permutation(p,p+6));
    for(M m=1;m<32768;m++)for(M q=m;q;q&=q-1)
        if(good[m^low(q)]) fixes[m]|=low(q);
    for(int i=0;i<32;i++){
        binom[i][0]=binom[i][i]=1;
        for(int j=1;j<i;j++) binom[i][j]=binom[i-1][j]+binom[i-1][j-1];
    }
}
struct Search{
    int L,n,b=0,h=0,need,prev[32],cap[32],suffix[8]={};
    M B[7],W[32],hist[32]={},row[7],F[32],rep[32],all,isolated=0;
    int loss[32];
    std::vector<M> groups,opts[7];
    U *cnt,*weighted;
    M *witness;
    bool found=false;

    M pack(M act){
        int a[6],k=0; M code=0;
        for(;act;act&=act-1){
            int u=ix(act);
            for(int j=0;j<k;j++) if(F[u]&bit(a[j])) code|=pairbit(k,j);
            a[k++]=u;
        }
        return code;
    }
    void mark(int a,int b){rep[a]|=bit(b);rep[b]|=bit(a);}
    bool outside(M O){
        M inside=all^O,act=0;
        for(M q=inside;q;q&=q-1) if(F[ix(q)]&inside) act|=low(q);
        int k=pc(act);
        if(k>8) return false;
        if(k<=6){
            M code=pack(act);
            if(good[code]) return true;
            M can=fixes[code];
            if(can){
                int a[6],i=0;
                for(M q=act;q;q&=q-1){
                    int u=ix(q);
                    for(int j=0;j<i;j++) if(can&pairbit(i,j)) mark(a[j],u);
                    a[i++]=u;
                }
            }
        }else{
            for(M q=act;q;q&=q-1){
                int u=ix(q); M nb=F[u]&act;
                if(nb&(nb-1)) continue;
                int v=ix(nb);
                M left=act^bit(u);
                if((F[v]&act)==bit(u)) left^=nb;
                if(pc(left)<=6 && good[pack(left)]) mark(u,v);
            }
        }
        return false;
    }
    int assess(int D){
        // A qualifying four-set O must meet at least D-11 edges.
        int lim=39-D;
        if(lim<0) return 0;
        M pool=0;
        std::fill(rep,rep+n,0);
        for(int i=0;i<n;i++){
            loss[i]=7-pc(F[i]);
            if(loss[i]<=lim) pool|=bit(i);
        }
        for(M a=pool;a;){
            M A=low(a);a-=A; int u=ix(A),l1=loss[u];
            for(M b=a;b;){
                M B1=low(b);b-=B1; int v=ix(B1);
                int l2=l1+loss[v]+pc(F[v]&A);
                if(l2>lim) continue;
                M S=A|B1;
                for(M c=b;c;){
                    M C=low(c);c-=C; int w=ix(C);
                    int l3=l2+loss[w]+pc(F[w]&S);
                    if(l3>lim) continue;
                    M T=S|C;
                    for(M d=c;d;d&=d-1){
                        int x=ix(d);
                        if(l3+loss[x]+pc(F[x]&T)<=lim && outside(T|bit(x))) return -1;
                    }
                }
            }
        }
        int r=0;
        for(int i=0;i<n;i++) r+=pc(rep[i]);
        return r/2;
    }
    void finish(int q){
        int D=28-b+h+q,r=0;
        if(D<=39){
            F[7]=127;
            for(int i=0;i<7;i++) F[i]=128|(127&~(B[i]|bit(i)))|(row[i]<<8);
            for(int j=0;j<L;j++) F[8+j]=hist[j]|(W[j]<<8);
            r=assess(D);
        }
        U weight=1;
        for(M g:groups){
            int left=pc(g),run=0; M old=~M(0);
            for(;g;g&=g-1){
                M x=hist[ix(g)];
                if(x!=old && run){
                    weight*=binom[left][run];left-=run;run=0;
                }
                old=x;run++;
            }
        }
        cnt[64*D+r+1]++;
        weighted[64*D+r+1]+=weight;
        if(r==D){found=true;std::copy(F,F+n,witness);}
    }
    void rec(int i,int q,M missing){
        if(found || q+suffix[i]<need || pc(missing)>7-i) return;
        if(i==7){finish(q);return;}
        for(M R:opts[i]){
            int k=pc(R);
            if(q+k+suffix[i+1]<need) continue;
            bool ok=true;
            for(M a=R;a;a&=a-1){
                int j=ix(a),p=prev[j];
                if(cap[j]==0 || (p>=0 && hist[p]==hist[j] && !(R&bit(p)))){ok=false;break;}
            }
            if(!ok) continue;
            row[i]=R;
            for(M a=R;a;a&=a-1){int j=ix(a);hist[j]|=bit(i);cap[j]--;}
            rec(i+1,q+k,missing&~R);
            for(M a=R;a;a&=a-1){int j=ix(a);hist[j]^=bit(i);cap[j]++;}
        }
    }
    Search(int len,const M *ba,const M *wa,int nr,const M *rr,U *counts,U *wc,M *wit):
          L(len),n(len+8),cnt(counts),weighted(wc),witness(wit){
        assert(n<32);
        all=bit(n)-1;
        std::copy(ba,ba+7,B);std::copy(wa,wa+L,W);
        for(int i=0;i<7;i++) b+=pc(B[i]);
        b/=2;
        for(int j=0;j<L;j++){
            h+=pc(W[j]);cap[j]=7-pc(W[j]);
            if(!W[j]) isolated|=bit(j);
            prev[j]=-1;
            for(int p=j-1;p>=0;p--) if(W[p]==W[j]){prev[j]=p;break;}
            if(prev[j]<0){
                M g=bit(j);
                for(int p=j+1;p<L;p++) if(W[p]==W[j]) g|=bit(p);
                groups.push_back(g);
            }
        }
        h/=2;need=std::max(0,9+b-h);
        if(need>14 || need>2*b || pc(isolated)>7) return;
        M active=0;
        for(int i=6;i>=0;i--){
            int maxk=0;
            for(int j=0;j<nr;j++){
                M r=rr[j];
                if(pc(r)>pc(B[i])) continue;
                bool ok=true;
                for(M q=r;q;q&=q-1) if(!cap[ix(q)]) ok=false;
                if(ok){opts[i].push_back(r);maxk=std::max(maxk,pc(r));active|=r;}
            }
            suffix[i]=suffix[i+1]+maxk;
        }
        if(suffix[0]<need || (isolated&~active)) return;
        int total=0;
        for(M a=active;a;a&=a-1) total+=cap[ix(a)];
        if(total<need) return;
        for(M a=active;a;a&=a-1){
            M z=low(a);int ub=cap[ix(z)];
            for(int i=0;i<7;i++){
                int m=0;for(M r:opts[i])m=std::max(m,pc(r&~z));ub+=m;
            }
            if(ub<need)return;
        }
        rec(0,0,isolated);
    }
};
extern "C" int batch(int L,int ng,const M *ba,const M *wa,int nr,const M *rr,U *cnt,U *wc,M *wit){
    for(int i=0;i<ng;i++){
        Search s(L,ba+7*i,wa,nr,rr,cnt,wc,wit);
        if(s.found) return 1;
    }
    return 0;
}
'''

def certify(f):
    n=len(f); s=n-10
    def one():
        for outside in it.combinations(range(n),4):
            keep=[i for i in range(n) if i not in outside]
            m=sum(1<<i for i in keep)
            active=[i for i in keep if f[i]&m]
            if len(active)>6: continue
            pathset=active+[i for i in keep if i not in active][:6-len(active)]
            center=sorted(set(keep)-set(pathset))
            for p in it.permutations(pathset):
                if all(not(f[i]>>j&1) for i,j in zip(p,p[1:])):
                    return center,p
        return None
    assert one() is None
    edges=[(i,j) for i in range(n) for j in range(i+1,n) if f[i]>>j&1]
    print("WITNESS n,s,D,F:",n,s,len(edges),edges,flush=True)
    for x,y in edges:
        f[x]^=1<<y; f[y]^=1<<x
        c,p=one()
        required=list(it.combinations(c,2))+list(it.product(c,p))+list(zip(p,p[1:]))
        assert len(c)==s and len(set(tuple(c)+p))==s+6
        assert all(not(f[i]>>j&1) for i,j in required)
        assert any({i,j}=={x,y} for i,j in required)
        print((x,y),c,p)
        f[x]^=1<<y; f[y]^=1<<x

with tempfile.TemporaryDirectory(prefix="p6_self_") as tmp:
    target=Path(tmp)/"search.so"
    compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([compiler,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",str(target)],
                   input=src,text=True,check=True)
    lib=ct.CDLL(str(target))
    M,U,P=ct.c_uint32,ct.c_uint64,ct.POINTER
    lib.batch.argtypes=[ct.c_int,ct.c_int,P(M),P(M),ct.c_int,P(M),P(U),P(U),P(M)]
    lib.init()
    def arr(a): return (M*len(a))(*a)
    gs=[tuple(sum(1<<j for j in g[i]) for i in range(7)) for g in nx.graph_atlas_g() if len(g)==7]
    bs=arr(sum((list(g) for g in gs),[]))
    ws=list(wshapes())
    assert len(gs)==1044 and len(ws)==215
    agg=Counter(); weighted=Counter(); bys=Counter(); byD=Counter(); best=(-1,None)
    now=time.monotonic()
    for seq,(key,w,rows) in enumerate(ws,1):
        c1=(U*4096)(); c2=(U*4096)(); wit=(M*(8+len(w)))()
        if lib.batch(len(w),len(gs),bs,arr(w),len(rows),arr(rows),c1,c2,wit):
            certify(list(wit))
            break
        for i,num in enumerate(c1):
            if not num: continue
            D,r=i//64,i%64-1
            cat="contains" if r==-1 else "saturated" if r==D else "fails"
            agg[cat]+=num; weighted[cat]+=c2[i]
            bys[len(w)-2,cat]+=num; byD[D,cat]+=num
            if D==37 and r>best[0]: best=(r,(len(w)-2,key))
        if seq%25==0 or seq==len(ws):
            print("W",seq,"/",len(ws),"last",key,"canonical",dict(agg),
                  "W-labelled",dict(weighted),"seconds",round(time.monotonic()-now,1),flush=True)
    else:
        def table(c):
            return [(v,*(c[v,k] for k in ("contains","fails","saturated"))) for v in sorted({v for v,k in c})]
        print("by s:",table(bys))
        print("by D:",table(byD))
        print("largest number of repairable edges at D=37:",best)
```
