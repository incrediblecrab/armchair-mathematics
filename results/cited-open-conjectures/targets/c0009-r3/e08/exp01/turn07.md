```python
from itertools import combinations
from collections import Counter
import ctypes as ct
import pathlib, subprocess, tempfile, time, random
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
native=r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
using M=uint32_t;
using Clock=std::chrono::steady_clock;
struct G { M r[24]{}, b[24]{}; };
static M low[25];
static int D,m,cut,anchor[16];
static char w[16];
static int pc(M a){return __builtin_popcount(a);}
static int idx(M a){return __builtin_ctz(a);}
static M bit(int i){return M(1)<<i;}
static void red(G &g,int i,int j){g.r[i]|=bit(j); g.r[j]|=bit(i);}
static void blue(G &g,int i,int j){g.b[i]|=bit(j); g.b[j]|=bit(i);}

// Unit propagation on the explicit path and perimeter clauses. For an
// ordered edge, count the longest red chain before and after that edge.
// Its being red would complete P8 iff those two counts sum to at least 6.
static bool close(G &g,int n){
    uint8_t A[24][24]{},B[24][24]{},P[24][24]{},Q[24][24]{};
    for(;;){
        M br[24]{},rr[24]{};
        int excess=0;
        for(int i=0;i<n;++i){
            if((g.b[i]&g.r[i]) || pc(g.b[i])>D)return false;
            excess+=std::max(0,pc(g.r[i])-(23-D));
        }
        if(excess>24*D-306)return false;
        for(int i=0;i<n;++i){
            M free=low[n]&~(bit(i)|g.b[i]|g.r[i]);
            if(pc(g.b[i])==D)rr[i]|=free;
            if(excess==24*D-306 && pc(g.r[i])>=23-D)br[i]|=free;
        }
        for(int z=2;z<n;++z)for(int i=0,j=z;j<n;++i,++j){
            A[i][j]=std::max(int(A[i+1][j]),(g.r[j]&bit(i+1))?1+B[i+1][j]:0);
            B[i][j]=std::max(int(B[i][j-1]),(g.r[i]&bit(j-1))?1+A[i][j-1]:0);
        }
        for(int z=n-1;z>=1;--z)for(int i=0,j=z;j<n;++i,++j){
            P[i][j]=j+1<n?std::max(int(P[i][j+1]),(g.r[i]&bit(j+1))?1+Q[i][j+1]:0):0;
            Q[i][j]=i?std::max(int(Q[i-1][j]),(g.r[j]&bit(i-1))?1+P[i-1][j]:0):0;
            if(A[i][j]+P[i][j]>=6 || B[i][j]+Q[i][j]>=6){
                br[i]|=bit(j); br[j]|=bit(i);
            }
            M cc=g.b[i]&g.b[j];
            if(!cc)continue;
            M inside=low[j]^low[i+1],outside=low[n]&~(inside|bit(i)|bit(j));
            M other=(cc&inside)?outside:inside;
            if(cc&other)return false;
            rr[i]|=g.b[j]&other; rr[j]|=g.b[i]&other;
        }
        bool more=false;
        for(int i=0;i<n;++i){
            M x=br[i]&~g.b[i],y=rr[i]&~g.r[i];
            if(!x&&!y)continue;
            more=true;
            if((x&(g.r[i]|y))||(y&g.b[i]))return false;
            while(x){int j=idx(x);x&=x-1;blue(g,i,j);}
            while(y){int j=idx(y);y&=y-1;red(g,i,j);}
        }
        if(!more)return true;
    }
}

using Leaf=int(*)(M*,M*);
static Leaf leaf;
static Clock::time_point deadline;
static uint64_t *vis,*passed;
static int stopped;
static M insertbit(M x,int p){return (x&low[p])|((x&~low[p])<<1);}
static void expand(const G &g,int t,int lo){
    if(stopped)return;
    if(Clock::now()>=deadline){stopped=2;return;}
    if(m+t==24){
        int res=leaf((M*)g.r,(M*)g.b);
        if(res!=0)stopped=res;
        return;
    }
    for(int h=lo;h<=m && !stopped;++h){
        int n=m+t,p=h+t,pre=(cut+h-1+m)%m;
        // Anchor labels below are circular; all t earlier outsiders
        // occur before the new one. Recover actual anchor positions from
        // the accumulated interleaving, not from circular labels.
        G base;
        for(int i=0;i<n;++i){
            int ii=i+(i>=p);
            base.r[ii]=insertbit(g.r[i],p); base.b[ii]=insertbit(g.b[i],p);
        }
        int prev[16];
        for(int i=0;i<m;++i){
            prev[i]=anchor[i]; anchor[i]+=(anchor[i]>=p);
        }
        red(base,p,anchor[0]);
        for(int side=0;side<2 && !stopped;++side){
            G x=base;
            for(int i=1;i<m;++i)
                if((i<=pre)==bool(side))red(x,p,anchor[i]);
            ++vis[t+1];
            if(close(x,n+1)){
                ++passed[t+1];
                expand(x,t+1,h);
            }
        }
        for(int i=0;i<m;++i)anchor[i]=prev[i];
    }
}
extern "C" {
void init(){for(int i=0;i<=24;++i)low[i]=bit(i)-1;}
int prop(int n,int d,M*r,M*b){
    D=d;G g;memcpy(g.r,r,n*4);memcpy(g.b,b,n*4);
    if(!close(g,n))return 0;
    memcpy(r,g.r,n*4);memcpy(b,g.b,n*4);return 1;
}
int run(const char *word,int c,int ms,Leaf f,uint64_t *a,uint64_t *b){
    strcpy(w,word);D=strlen(w);m=D+1;cut=c;
    deadline=Clock::now()+std::chrono::milliseconds(ms);
    leaf=f;vis=a;passed=b;stopped=0;G g;
    for(int i=0;i<m;++i)anchor[i]=(i-c+m)%m;
    for(int i=1;i<m;++i){
        blue(g,anchor[0],anchor[i]);
        for(int j=i+1;j<m;++j)
            if(w[i-1]!='U'||w[j-1]!='W')red(g,anchor[i],anchor[j]);
    }
    vis[0]=1;
    if(close(g,m)){passed[0]=1;expand(g,0,0);}
    return stopped;
}
}
'''
tmp=tempfile.TemporaryDirectory()
p=pathlib.Path(tmp.name)
(p/'p.cc').write_text(native)
subprocess.run(['c++','-std=c++17','-O3','-shared','-fPIC',str(p/'p.cc'),'-o',str(p/'p.so')],check=True)
lib=ct.CDLL(str(p/'p.so')); lib.init()
M=ct.c_uint32; MP=ct.POINTER(M); LP=ct.POINTER(ct.c_uint64)
callback=ct.CFUNCTYPE(ct.c_int,MP,MP)
lib.prop.argtypes=[ct.c_int,ct.c_int,MP,MP]
lib.run.argtypes=[ct.c_char_p,ct.c_int,ct.c_int,callback,LP,LP]

def patterns(n):
    paths=[]
    for a,b,c,d,e,f,g,h in combinations(range(n),8):
        paths.extend((((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)),
                      ((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e))))
    cycles=[((a,b),(b,c),(c,d),(a,d)) for a,b,c,d in combinations(range(n),4)]
    return paths,cycles

def masks(n,edges):
    A=(M*n)()
    for i,j in edges: A[i]|=1<<j; A[j]|=1<<i
    return A

# Independent clause-by-clause closure tests, not just model spot checks.
rng=random.Random(3419661); n=10; ed=list(combinations(range(n),2))
P,C=patterns(n); checks=Counter()
for _ in range(250):
    colors=rng.choices(range(3),weights=(3,4,3),k=len(ed))
    rr={e for e,z in zip(ed,colors) if z==1}; bb={e for e,z in zip(ed,colors) if z==2}
    ar,ab=masks(n,rr),masks(n,bb)
    ok=bool(lib.prop(n,14,ar,ab))
    while True:
        r0,b0=len(rr),len(bb)
        for fam,col,opp in ((P,rr,bb),(C,bb,rr)):
            for form in fam:
                left=[e for e in form if e not in col]
                if not left: break
                if len(left)==1: opp.add(left[0])
            else: continue
            break
        else:
            if len(rr)!=r0 or len(bb)!=b0: continue
            assert ok and list(ar)==list(masks(n,rr)) and list(ab)==list(masks(n,bb))
            checks['consistent']+=1
            break
        assert not ok
        checks['contradiction']+=1
        break
print("independent closure checks",dict(checks),flush=True)

def bad(e):
    m=len(e); L=R=e
    for k in range(3,9):
        A=[[0]*m for _ in e]; B=[[0]*m for _ in e]
        for j in range(k-1,m):
            acc=0
            for i in range(j-k+1,-1,-1):
                acc|=R[i+1][j]; A[i][j]=e[i][j]&acc
        for i in range(m-k+1):
            acc=0
            for j in range(i+k-1,m):
                acc|=L[i][j-1]; B[i][j]=e[i][j]&acc
        L,R=A,B
    z=0
    for i,j in combinations(range(m),2):z|=L[i][j]|R[i][j]
    return z

def reps14():
    W=[]
    for p in combinations(range(14),7):
        w=''.join('U' if i in p else 'W' for i in range(14))
        if all(w[:i].count('W')+w[i:].count('U')<=7 for i in range(15)): W.append(w)
    F=(1<<len(W))-1
    U=[0]+[sum(1<<j for j,w in enumerate(W) if w[i]=='U') for i in range(14)]
    r=[[0]*15 for _ in range(15)]
    for i,j in combinations(range(1,15),2):r[i][j]=r[j][i]=F^(U[i]&~U[j])
    out=[]
    for c in range(15):
        o=[(i+c)%15 for i in range(15)]
        z=bad([[r[i][j] for j in o] for i in o])
        for j,w in enumerate(W):
            mirror=(w[::-1].translate(str.maketrans('UW','WU')),(1-c)%15)
            if not (z>>j)&1 and (w,c)<=mirror:out.append((w,c))
    assert len(W)==429 and len(out)==67
    return out

# Natural-order SAT for any full interleaving left by propagation.
n=24; ed=list(combinations(range(n),2)); E={e:i+1 for i,e in enumerate(ed)}
nv=len(E); cnf=[]
for v in range(n):
    f=CardEnc.atmost([E[e] for e in ed if v in e],bound=14,top_id=nv,encoding=EncType.seqcounter)
    nv=f.nv; cnf.extend(f.clauses)
f=CardEnc.atleast(list(E.values()),bound=153,top_id=nv,encoding=EncType.totalizer)
nv=f.nv; cnf.extend(f.clauses)
for a,b,c,d in combinations(range(n),4):cnf.append([-E[a,b],-E[b,c],-E[c,d],-E[a,d]])
L={}; R={}
for k in range(2,9):
    for width in range(k-1,n):
        for i in range(n-width):
            j=i+width
            for h,inn,sm,xx in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                if k<8:
                    nv+=1; z=[nv]; h[k,i,j]=nv
                else:z=[]
                if (k,*sm) in h:cnf.append([-h[k,*sm]]+z)
                cnf.append([E[i,j]]+([-inn[k-1,*xx]] if k>2 else [])+z)
S=Solver(name='cadical195',bootstrap_with=cnf)

def verify(blue):
    P=Q=C=0
    for a,b,c,d,e,f,g,h in combinations(range(24),8):
        P+=blue.isdisjoint(((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
        Q+=blue.isdisjoint(((a,h),(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)))
    for a,b,c,d in combinations(range(24),4):
        C+=all(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
    return P,Q,C

found=[]; errors=[]; sats=Counter()
@callback
def leaf(r,b):
    try:
        A=[-E[i,j] for i,j in ed if (r[i]>>j)&1]+[E[i,j] for i,j in ed if (b[i]>>j)&1]
        S.conf_budget(3000)
        res=S.solve_limited(assumptions=A)
        sats[str(res)]+=1
        if res is None:return 3
        if not res:return 0
        pos=set(x for x in S.get_model() if x>0)
        blue={e for e in ed if E[e] in pos}
        counts=verify(blue)
        assert counts==(0,0,0),counts
        found.append(sorted(blue))
        print("K24 BLUE",sorted(blue),"sets tested",comb(24,8),comb(24,4),"counts",counts,flush=True)
        return 1
    except BaseException as e:
        errors.append(repr(e))
        return 4

rows=reps14(); live=[]; totals=[0]*10; totalpassed=[0]*10; spent=Counter()
for j,(w,c) in enumerate(rows):
    a=(ct.c_uint64*10)(); b=(ct.c_uint64*10)()
    res=lib.run(w.encode(),c,3000,leaf,a,b)
    if errors:raise RuntimeError(errors)
    if found:break
    for k in range(10):totals[k]+=a[k]; totalpassed[k]+=b[k]
    spent[res]+=1
    if res:live.append((j,w,c,res))
    if res or j%10==0:print("rep",j,w,c,"status",res,"passed by outsiders",list(b),
                               "sec",round(time.monotonic()-start,1),flush=True)
print("0=exhausted, 2=clock, 3=SAT conflict budget:",dict(spent))
print("visits by outsiders:",totals,"passed:",totalpassed,"leaf SAT:",dict(sats))
print("unresolved representatives:",live,flush=True)
if not found and live:
    left=[]
    for i,(j,w,c,_) in enumerate(live):
        ms=min(20000,int(1000*(272-(time.monotonic()-start))/(len(live)-i)))
        if ms<100: left+=live[i:];break
        a=(ct.c_uint64*10)(); b=(ct.c_uint64*10)()
        res=lib.run(w.encode(),c,ms,leaf,a,b)
        if errors:raise RuntimeError(errors)
        if found:break
        if res:left.append((j,w,c,res))
        print("second pass",j,res,"full leaves",a[9],b[9],flush=True)
    print("still unresolved",left,"leaf outcomes",dict(sats),flush=True)
S.delete(); tmp.cleanup()
```
