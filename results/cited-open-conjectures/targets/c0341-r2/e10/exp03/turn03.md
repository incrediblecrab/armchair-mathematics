```python
import ctypes as C
import itertools as it
import os, random, subprocess, tempfile
from time import monotonic
from collections import Counter
from pysat.solvers import Solver, NoSuchSolverError

# Per retention pattern, project each independent-set cut onto just the
# chords still possible. Separate by minimum projected clause length.
start = monotonic()
end = start + 267
tmp = tempfile.TemporaryDirectory()
src = r'''
#include <cstdint>
#include <algorithm>
#include <unordered_set>
using W=uint64_t;
static W H[47],U[47],out[180][128],salt[47][47];
static int cnt[180],best,extra;
static std::unordered_set<W> seen[180];
static const W alt=0x5555555555555555ULL;
inline int pc(W x){return __builtin_popcountll(x);}
inline int cap(W z){
    return std::min(pc((z|(z>>1))&alt),pc(((z<<1)|z)&alt));
}
void dfs(W q,W free,W I,int k,int cost){
    while(q && cap(q)>=k){
        if(cost+std::max(0,k-cap(q&free))>best+extra) return;
        W bit=q&-q; q-=bit;
        int v=__builtin_ctzll(bit), s=cost+pc(U[v]&I);
        if(s>best+extra) continue;
        if(k>1){dfs(q&~H[v],free&~U[v],I|bit,k-1,s);}
        else {
            if(s<best)best=s;
            if(cnt[s]<128){
                W hash=0,J=I|bit;
                for(W a=J;a;a&=a-1){
                    int w=__builtin_ctzll(a);
                    for(W c=(a&(a-1))&U[w];c;c&=c-1)
                        hash^=salt[w][__builtin_ctzll(c)];
                }
                if(seen[s].insert(hash).second)out[s][cnt[s]++]=J;
            }
        }
        if(!best)return;
    }
}
extern "C" int sep(W* h,W* u,W* buf,int d){
    W state=56473238476013ULL;
    for(int i=0;i<47;i++)for(int j=0;j<47;j++){
        state^=state<<13;state^=state>>7;state^=state<<17;salt[i][j]=state;
    }
    for(int i=0;i<47;i++){H[i]=h[i];U[i]=u[i]&~h[i];}
    for(int i=0;i<180;i++){cnt[i]=0;seen[i].clear();}
    best=172;extra=d;
    W all=(1ULL<<47)-1;
    dfs(all,all,0,19,0);
    int len=0;
    for(int s=best;s<=std::min(171,best+d);s++)
        for(int j=0;j<cnt[s];j++)buf[len++]=out[s][j];
    return len;
}
'''
cpp = os.path.join(tmp.name,"sep.cpp")
so = os.path.join(tmp.name,"sep.so")
with open(cpp,"w") as f: f.write(src)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",cpp,"-o",so],check=True)
lib=C.CDLL(so)
W=C.c_uint64
arr=W*47
buf=(W*1024)()
lib.sep.argtypes=[C.POINTER(W)]*3+[C.c_int]
lib.sep.restype=C.c_int

n,b,mx=47,19,(1<<47)-1
V=range(n)
def edge(u,v): return (u,v) if u<v else (v,u)
def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z-=a
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
def join(A,z):
    y=0
    for v in bits(z): y|=A[v]
    return y
def add_edge(A,e):
    u,v=e
    A[u]|=1<<v
    A[v]|=1<<u
R=[(1<<((u-1)%n))|(1<<((u+1)%n)) for u in V]
ch=[(u,v) for u,v in it.combinations(V,2) if min(v-u,n-v+u) not in (1,2,4)]
m=len(ch)
ix={e:j for j,e in enumerate(ch)}
P=[[p*m+ix[edge((p-i)%n,(p+4*i+1)%n)] for i in range(1,9)] for p in (0,1)]
old=set(sum(P,[]))
X=[sum(1<<j for j,f in enumerate(ch) if cross(e,f)) for e in ch]
maps=[[(a+s*v)%n for v in V] for a in V for s in (1,-1)]
emap=[[ix[edge(g[u],g[v])] for u,v in ch] for g in maps]
rng=random.Random(4719)
jobs=[tuple(A+B) for A in it.combinations(P[0],4) for B in it.combinations(P[1],4)]
rng.shuffle(jobs)
def images(T):
    ans=set()
    for g in emap:
        for flip in (0,1):
            S=tuple(sorted(((l//m)^flip)*m+g[l%m] for l in T))
            if all(l in old for l in S): ans.add(S)
    return ans
membership={l:sum(1<<j for j,K in enumerate(jobs) if l in K) for l in old}
covered=0
cores=set()
def learn(K):
    global covered
    for T in images(K)-cores:
        cores.add(T)
        z=(1<<len(jobs))-1
        for l in T: z&=membership[l]
        covered|=z

seed=[sum(1<<v for v in V if (c-b*v)%n<b) for c in V]
def domain(K):
    A=R.copy()
    blocks=[0,0]
    for l in K:
        add_edge(A,ch[l%m]); blocks[l//m]|=X[l%m]
    d2=[join(A,z) for z in A]
    d4=[join(d2,z) for z in d2]
    choices={}
    U=A.copy()
    for j,(u,v) in enumerate(ch):
        if (d4[u]|A[u])>>v&1: continue
        pages=tuple(p for p in (0,1) if not (blocks[p]>>j&1))
        if pages:
            choices[j]=pages
            add_edge(U,(u,v))
    return A,U,choices

def smallcuts(A,U):
    size=lib.sep(arr(*A),arr(*U),buf,3)
    return list(buf[:size])

def shortcycles(A):
    bad=set()
    def visit(path,v):
        for w in bits(A[v]):
            if w==path[0]:
                if len(path) in (3,5) and path[1]<v: bad.add(path)
            elif w>path[0] and w not in path and len(path)<5:
                visit(path+(w,),w)
    for u in V: visit((u,),u)
    return bad

counts=Counter()
mins=Counter()
candidate=None
def solve(K,seconds):
    global candidate
    until=min(end,monotonic()+seconds)
    A,U,choices=domain(K)
    pool={ch[j]:j for j in choices}
    def cut(I):
        return tuple(j for u in bits(I) for v in bits(U[u]&I&~((1<<(u+1))-1))
                     if (j:=pool.get((u,v))) is not None)
    def witness(H,I):
        return all(not H[v]&I for v in bits(I))
    def separate(H):
        S=smallcuts(H,U)
        assert all(witness(H,I) and I.bit_count()==b for I in S)
        return S
    init=separate(A)
    assert init
    initial=[cut(I) for I in init]
    mins[min(map(len,initial))]+=1
    if () in initial:
        counts["root witness"]+=1
        return True
    try: sol=Solver(name="cadical195")
    except NoSuchSolverError: sol=Solver(name="g4")
    with sol:
        # Only activate chords when a projected hitting clause uses them.
        # Removing every unmentioned optional chord preserves feasibility.
        active={}
        learned=set()
        even=[[(1<<v) for v in V],A]
        for i in range(2,4):
            even.append([join(A,z) for z in even[-1]])
        def activate(j):
            if j in active:return
            u,v=ch[j]
            # Precompute which previously activated chords give a short
            # odd cycle with j and the mandatory graph. The rest of the
            # cycle is two walks of total length one or three.
            badrows=[0]*n
            for i in range(4):
                z=even[3-i][v]
                for w in bits(even[i][u]): badrows[w]|=z
                z=even[3-i][u]
                for w in bits(even[i][v]): badrows[w]|=z
            ps=choices[j]
            for h,qs in active.items():
                x,y=ch[h]
                if (badrows[x]>>y)&1:
                    sol.add_clause([-1-h,-1-j])
                elif (X[j]>>h)&1:
                    for p in ps:
                        if p in qs:
                            sol.add_clause([-(p+1)*m-j-1,-(p+1)*m-h-1])
            active[j]=ps
            ys=[(p+1)*m+j+1 for p in ps]
            sol.add_clause([-j-1]+ys)
            for y in ys:sol.add_clause([-y,j+1])
            if len(ys)==2: sol.add_clause([-ys[0],-ys[1]])
        def load(c):
            if c in learned:return
            learned.add(c)
            for j in c: activate(j)
            sol.add_clause([j+1 for j in c])
        for I in seed:
            assert witness(A,I)
            load(cut(I))
        for c in sorted(set(initial),key=len):load(c)
        while monotonic()<until:
            sol.conf_budget(1800)
            res=sol.solve_limited()
            if res is None:continue
            if not res:
                counts["SAT refutations"]+=1
                return True
            pos={x for x in sol.get_model() if x>0}
            M=[j for j in active if j+1 in pos]
            H=A.copy()
            for j in M:add_edge(H,ch[j])
            cycles=shortcycles(H)
            for path in cycles:
                q=[pool[e] for u,v in zip(path,path[1:]+path[:1]) if (e:=edge(u,v)) in pool]
                assert len(q)>=3
                sol.add_clause([-j-1 for j in q])
            S=separate(H)
            counts["models"]+=1
            if S:
                found={cut(I) for I in S}
                assert not found.intersection(learned)
                for c in sorted(found,key=len):load(c)
            elif not cycles:
                pages=[[ch[l%m] for l in K if l//m==p]+
                       [ch[j] for j in M if (p+1)*m+j+1 in pos] for p in (0,1)]
                assert all(not cross(e,f) for page in pages for e,f in it.combinations(page,2))
                # Independent second enumeration, without cost pruning.
                from functools import lru_cache
                @lru_cache(None)
                def count(z,k):
                    if not k:return 1
                    if z.bit_count()<k:return 0
                    a=z&-z;v=a.bit_length()-1
                    return count(z^a,k)+count((z^a)&~H[v],k-1)
                alpha=next(k for k in range(19,0,-1) if count(mx,k))
                assert alpha<19
                candidate=(pages,alpha)
                return False
    counts["timeout"]+=1
    return False

# Try independent jobs rather than treating a global timeout as evidence.
j=0
while j<len(jobs) and monotonic()<end and candidate is None:
    if not (covered>>j&1):
        K=jobs[j]
        if solve(K,2.4):learn(K)
    j+=1
    if j in (1,5,20,60,150) or j%300==0:
        print("jobs scanned",j,"excluded",covered.bit_count(),"min blocker counts",dict(mins),
              "stats",dict(counts),"sec",round(monotonic()-start,1),flush=True)
print("FINAL scanned",j,"excluded",covered.bit_count(),"/4900","minima",dict(mins),
      "stats",dict(counts),"candidate",candidate,flush=True)
tmp.cleanup()
```
