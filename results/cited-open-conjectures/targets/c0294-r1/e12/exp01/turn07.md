```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from math import comb
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Test at the threshold actually needed for the binomial mean.
W=(0,0,3,6,14,22,30,38,75)
mean=Q(20*sum(comb(16,i)*W[abs(i-8)] for i in range(17)),65536)
K=int(mean)
print("binomial mean",str(mean),"sufficient integer failure cost",K+1,flush=True)

# Independent short Hall certificate: do not solve any orientation flows.
# For each union U of the four Hall roles, sum_U d is at least the internal
# edge count plus the number of forced arcs from U to its complement.
# A possibly DIFFERENT union can certify each hinge sum (d-j)_+.
def rows(h):
    return [(h,a,4-h-x-a,x) for x in range(5-h) for a in range(5-h-x)]
def halls():
    for h in range(1,5):
        for first in rows(h):
            for rest in combinations_with_replacement(rows(0),4):
                p=(first,)+rest
                if sum(t[3] for t in p)!=h-1: continue
                a,b=(sum(t[i] for t in p) for i in (1,2))
                if a>b: continue
                if a==b:
                    q=tuple((d,r,l,x) for d,l,r,x in p)
                    if p>(q[0],)+tuple(sorted(q[1:],key=lambda t:(t[3],t[1]))): continue
                yield p
def hallbound(p):
    size=[sum(t[i] for t in p) for i in range(4)]
    inner=[(n*n-sum(t[i]**2 for t in p))//2 for i,n in enumerate(size)]
    edges={(i,j):size[i]*size[j]-sum(t[i]*t[j] for t in p)
           for i,j in combinations(range(4),2)}
    # Role order: I, A=S\T, B=T\S, X=neither. B -> I -> A, B -> A.
    forced={(2,0),(0,1),(2,1)}
    bysize={}
    for mask in range(16):
        U={i for i in range(4) if mask>>i&1}
        n=sum(size[i] for i in U)
        lb=sum(inner[i] for i in U)
        for (i,j),m in edges.items():
            if ((i in U and j in U) or
                (i in U and (i,j) in forced) or
                (j in U and (j,i) in forced)): lb+=m
        bysize[n]=max(bysize.get(n,0),lb)
    f=[W[abs(i-8)] for i in range(17)]
    return 20*f[0]+160*(f[1]-f[0])+sum(
        (f[j+1]-2*f[j]+f[j-1])*max(v-j*n for n,v in bysize.items())
        for j in range(1,16))
hb=Counter(hallbound(p) for p in halls())
print("four-role Hall certificate",sum(hb.values()),"minimum",min(hb),
      "not certified at binomial threshold",sum(v for k,v in hb.items() if k<=K),flush=True)

# Test a WEAKER ordering condition than the single-color rectangle used
# in earlier experiments. Here the exceptional color can vary from ARC
# TO ARC: on a backward arc x -> y, color(succ(x))=color(pred(y)).
# This experiment does not infer the existence of this ordering from
# Yeo's connectivity corollary. Keep that structural dependency separate.
@lru_cache(None)
def eq(n,s):
    if not n: return 0 if s==0 else 10**6
    q,r=divmod(abs(s),n)
    return 10**6 if q>8 or q==8 and r else (n-r)*W[q]+(r*W[q+1] if r else 0)
@lru_cache(None)
def profiles(t):
    return tuple(a for a in combinations_with_replacement(range(5),5)
                 if sum(a)==t and 2*a[-1]<=t)
def missing(a):
    return sum(i*(4-i) for i in a)
def crossing(a):
    return sum(a)*(20-sum(a))-missing(a)
@lru_cache(None)
def endlo(t):
    # At most missing(a) exceptional arcs: their pairs (succ(x),pred(y))
    # are distinct same-color cross pairs. Also count every absent edge
    # in the ORIGINAL cut when converting its imbalance to a score sum.
    return min((crossing(a)+1)//2-missing(a) for a in profiles(t))
@lru_cache(None)
def twocost(t,u):
    return min(eq(t,s)+eq(u,v)+eq(20-t-u,-s-v)
               for s in range(endlo(t),8*t+1)
               for v in range(-8*u,-endlo(u)+1))
def lens(n):
    if not n: yield ()
    for k in range(3,n+1):
        for p in lens(n-k): yield (k,)+p
L=[p for p in lens(20) if len(p)>=3]
mn=min(twocost(p[0],p[-1]) for p in L)
bad=[p for p in L if twocost(p[0],p[-1])<=K]
print("arc-specific colors, >=3 ordered cycles:",len(L),"end minimum",mn,
      "uncovered",len(bad),bad[:30],flush=True)

def maxsum(t):
    return max(s for s in range(8*t+1) if eq(t,s)+eq(20-t,s)<=K)
def need(a):
    return (crossing(a)+1)//2-maxsum(sum(a))
def words(t):
    # Restricted-growth labels and rotation symmetry; NOT reflection.
    def gen(w):
        if len(w)==t:
            if w[-1]==w[0]: return
            a=tuple(w.count(i) for i in range(5))
            if missing(a)<need(a): return
            for off in range(1,t):
                r=w[off:]+w[:off]; mp={}; rw=[]
                for c in r:
                    if c not in mp: mp[c]=len(mp)
                    rw.append(mp[c])
                if tuple(rw)<w: return
            yield w
            return
        for c in range(min(4,max(w)+1)+1):
            if c!=w[-1] and w.count(c)<4: yield from gen(w+(c,))
    yield from gen((0,))
todo=[]
for t in range(3,11):
    ps=[a for a in profiles(t) if missing(a)>=need(a)]
    if not ps:
        print("two-cycle size",t,"excluded by score sums",flush=True); continue
    ws=list(words(t))
    print("two-cycle size",t,"possible profiles",[(a,missing(a)-need(a)) for a in ps],
          "short cycle words",ws,flush=True)
    todo.extend(ws)

# For each remaining short-cycle word, encode only the long-cycle colors
# and cross arcs. Internal chords are omitted: every Hamilton blocker must
# therefore be a cycle made entirely from the two base cycles and cross arcs.
# Reversing all arcs and reversing the factor order preserves the weak
# condition, so the shorter of two cycles can be designated first.
def build(w):
    t=len(w); b=20-t; a=tuple(w.count(i) for i in range(5))
    P=IDPool(); C=[[P.id() for k in range(5)] for j in range(b)]
    fw=[[P.id() for j in range(b)] for i in range(t)]
    bw=[[P.id() for j in range(b)] for i in range(t)]
    sk=[]; F=[]
    def atmost(v,k):
        if k<len(v): F.extend(CardEnc.atmost(v,k,vpool=P,encoding=EncType.seqcounter).clauses)
    for j in range(b):
        F.append(C[j]); atmost(C[j],1)
        for z in range(5): F.append([-C[j][z],-C[(j+1)%b][z]])
    for z in range(5): atmost([c[z] for c in C],4-a[z])
    if a[0]<4: F.append([C[0][0]]) # rotate B to an occurrence of color zero
    for i in range(t):
        for j in range(b):
            f,g=fw[i][j],bw[i][j]
            same=C[j][w[i]]
            eligible=C[(j+1)%b][w[(i-1)%t]]
            F.extend(([-f,-g],[-same,-f],[-same,-g],[same,f,g],[-g,eligible]))
            z=P.id(); sk.append(z); F.append([-eligible,g,z])
    atmost(sk,missing(a)-need(a))
    for i,k in combinations(range(t),2):
        for j in range(b):
            for h in range(b):
                if j==h: continue
                # These four arcs traverse all four cut segments in one
                # cycle, in contrast to two independent two-switches.
                F.append([-bw[i][j],-bw[k][h],
                          -fw[(i-1)%t][(h+1)%b],-fw[(k-1)%t][(j+1)%b]])
    return F,C,fw,bw

def ham(out):
    @lru_cache(None)
    def dfs(v,rem):
        if not rem: return () if out[v]&1 else None
        opts=out[v]&rem
        while opts:
            z=opts&-opts; opts-=z; u=z.bit_length()-1
            r=dfs(u,rem^z)
            if r is not None: return (u,)+r
        return None
    r=dfs(0,(1<<20)-2); dfs.cache_clear()
    return None if r is None else (0,)+r

def rup(F,proof):
    # Ignoring deletions is sound for RUP. A rejected line is reported,
    # never silently accepted as a RAT inference.
    with Solver(name='m22',bootstrap_with=F) as ck:
        for i,line in enumerate(proof):
            if line.startswith('d'): continue
            q=list(map(int,line.split()))
            assert q and q.pop()==0
            ok,_=ck.propagate(assumptions=[-z for z in q])
            if ok:
                # MiniSat's propagate does not expose a pre-existing
                # root-level conflict in all python-sat builds.
                if ck.get_status() is False: return ("root UNSAT",i)
                return ("unverified RUP",i)
            if not q: return ("RUP",i+1)
            ck.add_clause(q)
    return ("no terminal empty",len(proof))

def run(w,limit):
    F,C,fw,bw=build(w); t=len(w); b=20-t; cuts=[]; paths=[]
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        tm=Timer(limit,sl.interrupt); tm.daemon=True; tm.start()
        try:
            while True:
                ans=sl.solve_limited(expect_interrupt=True)
                if ans is None: return ("timeout",len(cuts))
                if not ans:
                    pr=sl.get_proof() or []
                    # Each added blocker is a verified Hamilton cycle.
                    # Replay against the static formula incl. all blockers.
                    return ("UNSAT",len(F),len(pr),rup(F+cuts,pr),
                            sha256('\n'.join(pr).encode()).hexdigest()[:20],paths)
                M={z for z in sl.get_model() if z>0}
                long=tuple(next(k for k,z in enumerate(c) if z in M) for c in C)
                out=[1<<((i+1)%t) for i in range(t)]+[1<<(t+(j+1)%b) for j in range(b)]
                for i in range(t):
                    for j in range(b):
                        f=fw[i][j] in M; g=bw[i][j] in M
                        assert f+g==(w[i]!=long[j])
                        if f: out[i]|=1<<(t+j)
                        if g:
                            assert w[(i-1)%t]==long[(j+1)%b]
                            out[t+j]|=1<<i
                path=ham(out)
                if path is None:
                    return ("survives base+cross tests",long,
                            tuple(hex(x) for x in out),len(cuts))
                clause=[]
                for u,v in zip(path,path[1:]+path[:1]):
                    assert out[u]>>v&1
                    if u<t<=v: clause.append(-fw[u][v-t])
                    if v<t<=u: clause.append(-bw[v][u-t])
                assert len(clause)>=2
                cuts.append(clause); paths.append(''.join("0123456789abcdefghij"[i] for i in path))
                sl.add_clause(clause)
        finally: tm.cancel()

start=monotonic()
for w in todo:
    if monotonic()-start>235: break
    ans=run(w,12)
    print("weak-order two-cycle",w,ans if ans[0]!='UNSAT' or len(ans[-1])<=10
          else ans[:-1]+(len(ans[-1]),),flush=True)
```
