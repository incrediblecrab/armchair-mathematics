```python
from itertools import combinations, permutations
from collections import Counter
import ctypes, os, shutil, subprocess, tempfile, time
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m>>v&1]
H = [e for e in E if e[0]>=7 and e[1]<7]
L = [e for e in E if e[0]<7 and e[1]>=7]
G = [g for g in combinations(L,2) if g[0][0]!=g[1][0] and g[0][1]!=g[1][1]]
assert (len(E),len(H),len(L),len(G))==(63,13,6,11)

# Normalize ONE anchor witness per fiber in the order X < S < Y,
# putting its tested copy at t0->h1. All other singleton arcs may be
# made straight without creating an X->Y crossing. Therefore canonical
# forward/backward closures force vertices into the original normalized
# X/Y, even though the canonical graph is NOT the actual graph.
#
# New joint-sign test: if t'0 is forced X and h'1 is forced Y, then
# the actual sign on t'->h' MUST be straight (except at the anchor).
# Search for four bypasses of a DIFFERENT heavy arc using only this
# forced rectangle. All four then survive in the ACTUAL signed graph.
src = r'''
#include <stdint.h>
#include <string.h>
typedef uint32_t U;
#define B(x) (1u<<(x))
#define ALL 16383u
static U dels[14][4][365];
static int nd[14][4],ready;
static void init(void){
    if(ready)return;
    for(int r=0;r<14;r++)for(U s=0;s<=ALL;s++)if(!(s&B(r))){
        int c=__builtin_popcount(s);
        if(c<=3)dels[r][c][nd[r][c]++]=s;
    }
    ready=1;
}
static U close1(const U *g,U x,U live){
    U todo=x;
    while(todo){int u=__builtin_ctz(todo);todo&=todo-1;
        U z=g[u]&live&~x; x|=z;todo|=z;}
    return x;
}
typedef struct {U i,j;} Rect;
static int pack(const U *g,U K,int t,int h,U *used){
    U a[28];
    for(int i=0;i<14;i++){a[i]=(K&B(i))?B(i+14):0;a[i+14]=g[i];}
    a[t+14]&=~B(h);
    for(int k=0;k<4;k++){
        int pre[28],q[28],lo=0,hi=1;q[0]=t+14;U seen=B(t+14);
        while(lo<hi && !(seen&B(h))){
            int v=q[lo++];U n=a[v]&~seen;seen|=n;
            while(n){int w=__builtin_ctz(n);n&=n-1;pre[w]=v;q[hi++]=w;}
        }
        if(!(seen&B(h)))return 0;
        for(int w=h;w!=t+14;){int v=pre[w];a[v]&=~B(w);a[w]|=B(v);w=v;}
    }
    *used=0;
    for(int i=0;i<14;i++)if((K&B(i)) && !a[i])*used|=B(i);
    return 1;
}
static int blocked(const U *g,const int *tt,const int *hh,int na,int anch,
                   U I,U J,Rect *cache,int *n){
    for(int i=0;i<*n;i++)if(!(cache[i].i&~I) && !(cache[i].j&~J))return 1;
    U K=I&J;
    for(int b=0;b<na;b++)if(b!=anch){
        int t=tt[b],h=hh[b];
        if(!(I&B(t)) || !(J&B(h)))continue;
        if(__builtin_popcount(g[t]&K&~B(h))<4)continue;
        U used;
        if(pack(g,K,t,h,&used)){
            if(*n<256){cache[*n]=(Rect){used|B(t),used|B(h)};(*n)++;}
            return 1;
        }
    }
    return 0;
}
int screen(const unsigned char *m){
    init();
    int tt[13],hh[13],na=0;
    for(int t=7;t<14;t++)for(int h=0;h<7;h++)
        if(m[t*14+h]){tt[na]=t;hh[na++]=h;}
    for(int a=0;a<na;a++){
        int t=tt[a],h=hh[a];
        U g[14]={0},gr[14]={0},F[28]={0},R[28]={0};
        for(int x=0;x<14;x++){
            F[x+14]|=B(x); /* sorted-shore implication */
            for(int y=0;y<14;y++){
                int k=m[14*x+y];if(!k)continue;
                if(x==t && y==h){F[x+14]|=B(y);continue;}
                if(x!=y){
                    g[x]|=B(y);gr[y]|=B(x);
                    F[x]|=B(y);F[x+14]|=B(y+14);
                }
                if(x==y || k==2){F[x]|=B(y+14);F[x+14]|=B(y);}
            }
        }
        for(int i=0;i<28;i++)for(U z=F[i];z;z&=z-1)R[__builtin_ctz(z)]|=B(i);
        Rect cache[256];int nc=0,escape=0,order[]={3,0,2,1};
        for(int b=0;b<na;b++)if(b!=a){
            U used;
            if(pack(g,ALL,tt[b],hh[b],&used))
                cache[nc++]=(Rect){used|B(tt[b]),used|B(hh[b])};
        }
        for(int d=0;d<4 && !escape;d++){
            int k=order[d],l=3-k;
            U II[365],JJ[365];
            for(int i=0;i<nd[t][k];i++)II[i]=close1(g,B(t),ALL^dels[t][k][i]);
            for(int j=0;j<nd[h][l];j++)JJ[j]=close1(gr,B(h),ALL^dels[h][l][j]);
            for(int i=0;i<nd[t][k] && !escape;i++)for(int j=0;j<nd[h][l];j++){
                U I=II[i],J=JJ[j];int hit=0;
                for(int c=0;c<nc;c++)if(!(cache[c].i&~I) && !(cache[c].j&~J)){hit=1;break;}
                if(hit)continue;
                U s=dels[t][k][i],z=dels[h][l][j],live=(ALL|(ALL<<14))^(s|(z<<14));
                /* With exactly these separator vertices, a lone upper S
                   forces lower X, and a lone lower S forces upper Y. */
                U x0=B(t)|(z&~s), y0=(B(h)|(s&~z))<<14;
                U X=close1(F,x0,live);
                if(X&y0)continue;
                U Y=close1(R,y0,live);
                if(blocked(g,tt,hh,na,a,(X|(X>>14))&ALL,(Y|(Y>>14))&ALL,cache,&nc))continue;
                escape=1;break;
            }
        }
        if(!escape)return 14*t+h;
    }
    return -1;
}
'''

def reach(a,r,live):
    seen = todo = 1<<r
    while todo:
        b=todo&-todo
        z=a[b.bit_length()-1]&live&~seen
        todo=(todo^b)|z
        seen|=z
    return seen

def verify_conn(A):
    rev=[sum(((m>>v)&1)<<i for i,m in enumerate(A)) for v in range(28)]
    count=0
    for k in range(4):
        for S in combinations(range(28),k):
            live=((1<<28)-1)^sum(1<<v for v in S)
            r=(live&-live).bit_length()-1
            count+=1
            X,Y=reach(A,r,live),reach(rev,r,live)
            if X!=live:return count,(X,live^X)
            if Y!=live:return count,(live^Y,Y)
    assert count==3683
    return count,None

def exact(M,g,p,deadline):
    # For a fixed repair a doubled pair forces both matchings, and a
    # loop forces the crossed one. Normalize a forest of singleton signs.
    arcs=[(x,y) for x in range(14) for y in range(14) if M[x,y]]
    hs=[e for e in H if M[e]]
    assert len(hs)==9
    pool=IDPool()
    par=list(range(14))
    def root(x):
        while par[x]!=x:x=par[x]
        return x
    sig={}
    for x,y in hs+[e for e in arcs if e not in hs]:
        if x==y or M[x,y]==2:continue
        X,Y=root(x),root(y)
        if X!=Y:par[Y]=X;sig[x,y]=0
        else:sig[x,y]=pool.id()
    assert all(sig[e]==0 for e in hs)
    slots=[]
    for x,y in arcs:
        if x==y: alts=[(1,0)]
        elif M[x,y]==2: alts=[(0,0),(1,0)]
        elif sig[x,y]: alts=[(0,-sig[x,y]),(1,sig[x,y])]
        else: alts=[(0,0)]
        for s in (0,1):
            for z,lit in alts:slots.append((x+14*s,y+14*(s^z),lit))
    with Solver(name='cadical195') as f:
        ws={}
        for t,h in hs:
            X,Y,S=([pool.id() for v in range(28)] for i in range(3))
            f.append_formula(CardEnc.atmost(S,3,vpool=pool,encoding=EncType.seqcounter).clauses)
            for x,y,z in zip(X,Y,S):
                for cl in ([x,y,z],[-x,-y],[-x,-z],[-y,-z]):f.add_clause(cl)
            f.add_clause([X[t]]);f.add_clause([Y[h]])
            for v,w,l in slots:
                if (v,w)!=(t,h):f.add_clause(([-l] if l else [])+[-X[v],-Y[w]])
            for (v,w),(U,V,_) in ws.items():
                if v==t or w==h:
                    A,B=(Y,V) if v==t else (X,U)
                    for x,y in zip(A,B):f.add_clause([-x,-y])
            ws[t,h]=X,Y,S
        while time.monotonic()<deadline:
            f.conf_budget(18000)
            res=f.solve_limited()
            if res is not True:return 'excluded' if res is False else 'unknown'
            model=set(f.get_model())
            A=[0]*28
            for t,h,l in slots:
                if not l or l in model:A[t]|=1<<h
            n,fail=verify_conn(A)
            if fail:
                X,Y=fail
                cls={l for t,h,l in slots if X>>t&1 and Y>>h&1}
                assert 0 not in cls and not cls&model
                f.add_clause(list(cls))
                continue
            cuts=[]
            for (t,h),(_,_,ss) in ws.items():
                for off in (0,14):
                    v,w=t+off,h+off
                    S=sorted((x+off)%28 for x,j in enumerate(ss) if j in model)
                    b=A.copy(); b[v]^=1<<w
                    assert len(S)<=3 and v not in S and w not in S
                    assert not (reach(b,v,((1<<28)-1)^sum(1<<x for x in S))>>w&1)
                    cuts.append((v,w,S))
            removed=[b for b in L if b not in g]
            switches=list(zip((H[i] for i in p),removed))
            tails={e:e[0] for e in E}
            for a,b in switches:tails[a],tails[b]=tails[b],tails[a]
            order=Counter();bits=0;reb=[0]*28
            for j,e in enumerate(E):
                t,h=tails[e],e[1]
                if M[t,h]==2:z=order[t,h];order[t,h]+=1
                else:z=int(t==h or sig.get((t,h),0) in model)
                bits|=z<<j
                for s in (0,1):reb[t+14*s]|=1<<(h+14*(s^z))
            assert reb==A
            deg=[(m.bit_count(),sum(q>>v&1 for q in A)) for v,m in enumerate(A)]
            assert all(min(d)>=4 and d!=(4,4) for d in deg)
            assert {(v,w) for v,w,_ in cuts}=={(v,w) for v,m in enumerate(A) for w in range(28)
                                                if m>>w&1 and deg[v][0]>4 and deg[w][1]>4}
            print("CANDIDATE lex E bits",bits,"both-sheet switches",switches,"masks",A,
                  "heavy separators",cuts,"connectivity passes",n,"degree histogram",Counter(deg),flush=True)
            return 'candidate'
    return 'unknown'

def run():
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        cc=shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
        assert cc
        c=os.path.join(d,'s.c');lib=os.path.join(d,'s.so')
        with open(c,'w') as f:f.write(src)
        subprocess.run([cc,'-O3','-fPIC','-shared',c,'-o',lib],check=True)
        fn=ctypes.CDLL(lib).screen
        fn.argtypes=[ctypes.c_void_p];fn.restype=ctypes.c_int
        def screen(m):return fn(m.ctypes.data)
        fixed=np.zeros((14,14),dtype=np.uint8)
        for e in E:
            if e not in L:fixed[e]=1
        perms=np.array(list(permutations(range(13),4)),dtype=np.int16)
        inds=np.arange(len(perms))
        T,A=np.array(H).T
        keys=np.sum(1<<perms,axis=1)
        core={}
        for ids in combinations(range(13),4):
            m=fixed.copy()
            for j in ids:m[H[j]]=0
            key=sum(1<<j for j in ids)
            core[key]=(m,screen(m))
        print("common interior + 9 heavy, removed-heavy sets excluded:",
              sum(z>=0 for m,z in core.values()),"of",len(core),
              "seconds",round(time.monotonic()-start,1),flush=True)
        total=Counter(); sample=[]; done=0
        for g in G:
            bykey={}
            for key,(m,z) in core.items():
                if z>=0:bykey[key]='core';continue
                q=m.copy()
                for e in g:q[e]=1
                if screen(q)>=0:bykey[key]='core+light'
            mats=np.broadcast_to(fixed,(len(inds),14,14)).copy()
            for e in g:mats[:,e[0],e[1]]=1
            rem=[e for e in L if e not in g]
            for j,(u,v) in enumerate(rem):
                t,h=T[perms[:,j]],A[perms[:,j]]
                mats[inds,t,h]-=1
                mats[inds,u,h]+=1
                mats[inds,t,v]+=1
            simple=(mats.max(axis=(1,2))<=2)&(mats.diagonal(axis1=1,axis2=2).max(axis=1)<=1)
            ct=Counter(); saved=0
            for j in range(len(inds)):
                if not simple[j]:ct['nonsimple']+=1
                elif int(keys[j]) in bykey:ct[bykey[int(keys[j])]]+=1
                elif screen(mats[j])>=0:ct['full rectangle']+=1
                else:
                    ct['rectangle survivor']+=1
                    if saved<160:
                        sample.append((mats[j].copy(),g,tuple(map(int,perms[j]))));saved+=1
                if j%128==0 and time.monotonic()-start>200:break
            done+=sum(ct.values())
            total.update(ct)
            print("retained",g,dict(ct),"elapsed",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>200:break
        print("joint rectangle totals",dict(total),"inspected",done,"of",11*17160,flush=True)
        # Exact joint endpoint SAT on residual explicit repairs, not on
        # individual witnesses with independently chosen sign patterns.
        counts=Counter()
        if sample:
            import random
            random.Random(402807).shuffle(sample)
        for m,g,p in sample:
            if time.monotonic()-start>252:break
            r=exact(m,g,p,start+254)
            counts[r]+=1
            if r=="candidate":break
        print("additional joint SAT on distinct rectangle survivors",dict(counts),
              "seconds",round(time.monotonic()-start,1),flush=True)
run()
```
