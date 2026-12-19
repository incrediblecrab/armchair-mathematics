```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
import ctypes as C
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

# Correct the previous residual-lemma degree bound: it is n-U[t-1],
# not n-U[t-1]+1. Recheck the only nontrivial bound used below.
ij = {e:i+1 for i,e in enumerate(combinations(range(11),2))}
cnf = [[-ij[a,d],-ij[b,d],-ij[b,c]] for a,b,c,d in combinations(range(11),4)]
cnf += [[ij[e] for e in combinations(T,2)] for T in combinations(range(11),4)]
with Cadical195(bootstrap_with=cnf) as s:
    s.conf_budget(300000)
    small = s.solve_limited()
U = [0,1,4,8,11 if small is False else 12]
while len(U) < 10:
    U.append(U[-1]+4)
print("11-vertex unrestricted check (False=UNSAT):",small,"valid U:",U,flush=True)

# A theory check for a partial mask. Given variables fixed red, take
# vertices that are pairwise definitely red and restrict to their common
# definitely-red neighbours. If the remaining order is >= U[need], the
# partial mask already forces a red k-clique in every AP4-free completion.
# For exact witness sizes, use the same search without the Ramsey shortcut.
src = r'''
#include <algorithm>
#include <cstdint>
#include <random>
#include <vector>
using namespace std;
using B=uint32_t;
using M=__uint128_t;
static int n,k,p,w,u[12],ev[32][32],out[90],calls;
static B farred[32],adj[32],full;
static M allv,lefts[90],above[90];
static mt19937 gen(782913);
static M bit(int j){return M(1)<<j;}
static int pc(B a){return __builtin_popcount(a);}
static int idx(B a){return __builtin_ctz(a);}
static bool force(B v,int t){
    if(pc(v)>=u[t])return true;
    while(pc(v)>=t){
        B b=v&-v; v-=b;
        if(force(v&adj[idx(b)],t-1))return true;
    }
    return false;
}
static void graph(M red){
    for(int i=0;i<n;++i){
        adj[i]=farred[i];
        for(int j=i+1;j<n && j<=i+w;++j)
            if(red&bit(ev[i][j]))adj[i]|=B(1)<<j;
    }
}
static bool ruled(M red){graph(red);return force(full,k);}
static M implied(M blue){
    M red=0;
    for(int i=0;i<p*w;++i){
        bool l=bool(blue&lefts[i]), a=bool(blue&above[i]);
        if(l && a)red|=bit(i);
        if(blue&bit(i)){
            if(l)red|=above[i];
            if(a)red|=lefts[i];
        }
    }
    return red;
}
extern "C" void init(int N,int K,int P,int W,const int *U){
    n=N;k=K;p=P;w=W;full=(B(1)<<n)-1;allv=bit(p*w)-1;
    copy(U,U+10,u);
    for(int i=0;i<n;++i){
        farred[i]=0;
        for(int j=i+1;j<n;++j)
            if(j-i>w)farred[i]|=B(1)<<j;else ev[i][j]=i%p*w+j-i-1;
    }
    for(int r=0;r<p;++r)for(int s=1;s<=w;++s){
        int q=r*w+s-1;lefts[q]=above[q]=0;
        for(int h=1;h<s;++h)lefts[q]|=bit(r*w+h-1);
        for(int h=s+1;h<=w;++h)above[q]|=bit(((r+s-h+p*2)%p)*w+h-1);
    }
}
static int exact(B v,B &wit){
    if(!v){wit=0;return 0;}
    B b=v&-v,A,D,R=v^b;
    int a=1+exact(R&adj[idx(b)],A);
    if(a>=pc(R)){wit=A|b;return a;}
    int d=exact(R,D);
    if(a>=d){wit=A|b;return a;}wit=D;return d;
}
extern "C" B witness(uint64_t lo,uint64_t hi){
    graph(allv^(M(lo)|(M(hi)<<64)));
    B wit;exact(full,wit);return wit;
}
// mode 0: a cut on red variables alone; 1: a cut on blue variables
// alone; 2: a mixed cut. Each deleted literal is tested from scratch.
extern "C" int cut(uint64_t lo,uint64_t hi,int mode,int *res){
    M blue=M(lo)|(M(hi)<<64), red=mode==1?0:allv^blue;
    if(mode==0)blue=0;
    M imp=implied(blue);
    if(!ruled(red|imp))return -1;
    vector<int> lits;
    for(int j=0;j<p*w;++j){
        if(red&bit(j))lits.push_back(j+1);
        if(blue&bit(j))lits.push_back(-j-1);
    }
    shuffle(lits.begin(),lits.end(),gen);
    if(mode==2 && gen()%2)
        stable_partition(lits.begin(),lits.end(),[](int a){return a>0;});
    int m=0;
    for(int a:lits){
        M b=bit(abs(a)-1);
        if(a>0){
            if(ruled((red^b)|imp))red^=b;else res[m++]=a;
        }else{
            M h=implied(blue^b);
            if(ruled(red|h)){blue^=b;imp=h;}else res[m++]=a;
        }
    }
    return m;
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/'oracle.cpp').write_text(src)
    subprocess.run(['c++','-std=c++17','-O3','-shared','-fPIC',
                    str(path/'oracle.cpp'),'-o',str(path/'oracle.so')],check=True)
    lib=C.CDLL(str(path/'oracle.so'))
    IP=C.POINTER(C.c_int)
    lib.init.argtypes=[C.c_int]*4+[IP]
    lib.cut.argtypes=[C.c_uint64,C.c_uint64,C.c_int,IP]
    lib.witness.argtypes=[C.c_uint64,C.c_uint64]
    lib.witness.restype=C.c_uint32
    us=(C.c_int*10)(*U)
    out=(C.c_int*90)()
    MASK=(1<<64)-1

    def search(n,k,p,seconds):
        from random import Random
        rng=Random(404*n+p)
        w=10
        start=monotonic()
        lib.init(n,k,p,w,us)
        def var(i,j):return (i%p)*w+j-i
        def vs(S):
            return tuple(sorted({var(i,j) for i,j in combinations(S,2) if j-i<=w}))
        aps={tuple(sorted({-var(a,d),-var(b,d),-var(b,c)}))
             for a,b,c,d in combinations(range(n),4) if d-a<=w}
        sat=Cadical195(bootstrap_with=sorted(aps))
        # Exact prefix/suffix ownership variables, shared by all translates.
        top=p*w
        def disj(a,b):
            nonlocal top
            if a==0:return b
            top+=1
            sat.add_clause([-a,top]);sat.add_clause([-b,top]);sat.add_clause([a,b,-top])
            return top
        L={};A={}
        for r in range(p):
            x=y=0
            for s in range(1,w+1):
                q=r*w+s;L[q]=x;x=disj(x,q)
                h=w+1-s;q=((r-h)%p)*w+h;A[q]=y;y=disj(y,q)
        for q in L:
            if L[q] and A[q]:sat.add_clause([-q,-L[q],-A[q]])
        # For a singleton, the degree is at least n-U[k-1].
        for i in range(n):
            inc=[var(min(i,j),max(i,j)) for j in range(n) if 0<abs(i-j)<=w]
            c=CardEnc.atleast(inc,bound=n-U[k-1],top_id=top,encoding=EncType.seqcounter)
            top=max(top,c.nv)
            for cl in c.clauses:sat.add_clause(cl)

        seen=set()
        def add(cl):
            key=tuple(sorted(cl))
            if key not in seen:
                seen.add(key);sat.add_clause(key)
        for rr in combinations(range(p),3):
            V=[i for i in range(n) if i%p in rr]
            for cl in {vs(T) for T in combinations(V,k)}:add(cl)

        def learn(blue,mode):
            m=lib.cut(blue&MASK,blue>>64,mode,out)
            if m>=0:add(out[:m])
        # Include many short partial-mask obstructions before solving.
        # All random seeds here are only a way of choosing valid clauses.
        for _ in range(700):
            q=list(range(p*w));rng.shuffle(q)
            b=sum(1<<j for j in q[:rng.randrange(3,p+2)])
            learn(b,0)

        # A compact exact circuit, not just sampled independent-set cuts:
        # g(j,H,t) says that no independent t-extension exists from j on,
        # conditional on the selected history H. Skipping and taking j
        # are both required to fail, unless a blue edge blocks the take.
        TRUE=top+1;top=TRUE;sat.add_clause([TRUE])
        @lru_cache(None)
        def g(j,H,t):
            nonlocal top
            if not t:return -TRUE
            if n-j<t:return TRUE
            skip=g(j+1,(H<<1)&1023,t)
            take=g(j+1,((H<<1)&1023)|1,t-1)
            blocked=[]
            h=H
            while h:
                b=h&-h;h-=b
                s=b.bit_length()
                blocked.append(var(j-s,j))
            if take==TRUE:return skip
            if not blocked and skip==TRUE:return take
            top+=1;v=top
            if skip!=TRUE:sat.add_clause([-v,skip])
            if take!=-TRUE:blocked.append(take)
            sat.add_clause([-v,*blocked])
            return v
        # Install shorter exact subcircuits as necessary conditions. Full
        # instances are separated by the native exact independent-set oracle.
        for m in (2*p,2*p+2):
            orig=n
            n=m
            for phase in range(min(p,orig-m+1)):
                # all phases use the same definition after shifting row indices
                oldvar=var
                def var(i,j,off=phase):return ((i+off)%p)*w+j-i
                # A separated tail can supply U^{-1}(orig-m-w) extra vertices.
                tail=max(orig-m-w,0)
                t=k-max(a for a in range(k) if U[a]<=tail)
                if phase==0 or t==k:sat.add_clause([g(0,0,t)])
                g.cache_clear();var=oldvar
            n=orig

        models=0;best=n+1;rows=None;status='TIME LIMIT'
        while monotonic()-start<seconds:
            sat.conf_budget(1500)
            ok=sat.solve_limited()
            if ok is None:continue
            if not ok:status='UNSAT';break
            models+=1
            b=sum(1<<(q-1) for q in sat.get_model() if 1<=q<=p*w)
            S=lib.witness(b&MASK,b>>64)
            a=S.bit_count()
            if a<best:
                best=a;rows=[(b>>(w*r))&1023 for r in range(p)]
            if a<k:status='COUNTEREXAMPLE';break
            V=[i for i in range(n) if S>>i&1]
            add(vs(V[:k]))
            for _ in range(30):
                T=sorted(rng.sample(V,k))
                for d in range(-T[0],min(p-T[0],n-T[-1])):
                    add(vs([i+d for i in T]))
            for mode in [0,1,2]*10:learn(b,mode)
        print((n,k,p),status,"models",models,"cuts",len(seen),
              "seconds",round(monotonic()-start,1),flush=True)
        if rows is not None:
            def blue(i,j):
                return 0<j-i<=w and rows[i%p]>>(j-i-1)&1
            aps=sum(blue(a,d) and blue(b,d) and blue(b,c)
                    for a,b,c,d in combinations(range(n),4))
            @lru_cache(None)
            def dp(j,H):
                if j==n:return 0
                nxt=(H<<1)&1023
                val=dp(j+1,nxt)
                if not any(H>>(s-1)&1 and blue(j-s,j) for s in range(1,min(w,j)+1)):
                    val=max(val,1+dp(j+1,nxt|1))
                return val
            assert (aps,dp(0,0))==(0,best)
            print("verified AP4",aps,"alpha",best,"rows",rows,flush=True)
        sat.delete()
    for p in (7,8):
        search(25,8,p,130)
```
