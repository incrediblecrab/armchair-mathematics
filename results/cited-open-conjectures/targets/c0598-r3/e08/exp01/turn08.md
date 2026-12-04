```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
import numpy as np
import time

# Order 23, Delta=9: enumerate every 13-vertex residual containing
# one of the classified 12-vertex connected three-cop induced subgraphs.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def grow(A,s):
    return tuple(a|(((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def components(A,s):
    while s:
        todo=s&-s
        c=0
        while todo:
            b=todo&-todo
            c|=b
            todo=(todo-b)|(A[b.bit_length()-1]&s&~c)
        yield c
        s &= ~c

def rows(A,pendant=False):
    # Forbid every partial assignment inducing P6 through a new vertex.
    # Free mask bits are enumerated by subset iteration, not by SAT.
    n=len(A)
    full=(1<<n)-1
    ok=bytearray(b'\1')*(1<<n)
    for k in ((4,5) if pendant else (5,)):
        for f in combinations(range(n),k):
            F=sum(1<<j for j in f)
            deg=[(A[j]&F).bit_count() for j in f]
            if max(deg)>2 or sum(deg) not in ((6,) if k==4 else (6,8)):
                continue
            cs=list(components(A,F))
            if len(cs)>(1 if k==4 else 2):
                continue
            ends=[[1<<j for j in bits(c) if (A[j]&c).bit_count()<=1] for c in cs]
            patterns=[sum(q) for q in product(*ends)]
            if not patterns: continue
            free=full^F
            for pat in patterns:
                # The free positions form disjoint shifted runs of mask indices.
                step=F&-F
                free_hi=free&~(step-1)
                s=free_hi
                while True:
                    i=pat|s
                    ok[i:i+step]=b'\0'*step
                    if not s: break
                    s=(s-1)&free_hi
    return ok

def one_win(A,c):
    while c&(c-1):
        for i in bits(c):
            ci=(A[i]|1<<i)&c
            if any(not (ci & ~(A[j]|1<<j)) for j in bits(A[i]&c)):
                c^=1<<i
                break
        else: return False
    return True

def escapes(A,U):
    n=len(A)
    cl=[s|1<<j for j,s in enumerate(A)]
    safe=np.array([U&~s for s in cl],dtype=np.int32)
    T=safe[:,None]&safe[None,:]
    if not T.all(): return False
    moves=[list(bits(a)) for a in cl]
    w=max(map(len,moves))
    ix=np.array([m+[m[0]]*(w-len(m)) for m in moves],dtype=np.intp)
    tabs=[]
    for lo in range(0,U.bit_length(),4):
        t=[0]*16
        for s in range(1,16):
            b=s&-s
            i=lo+b.bit_length()-1
            t[s]=t[s-b]|(cl[i]&U if i<n else 0)
        tabs.append(np.array(t,dtype=np.int32))
    while True:
        M=np.zeros_like(T)
        for k,t in enumerate(tabs): M|=t[(T>>(4*k))&15]
        M=np.bitwise_and.reduce(M[ix],axis=1)
        M=np.bitwise_and.reduce(M.T[ix],axis=1).T
        W=T&M
        if not W.all(): return False
        if np.array_equal(T,W): return True
        T=W

def graph(A):
    return nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})

class Reps:
    def __init__(self): self.buckets={}; self.items=[]
    def add(self,A,tag):
        # Triangle counts refine a degree fingerprint, then exact isomorphism.
        key=tuple(sorted((s.bit_count(),sum((A[j]&s).bit_count() for j in bits(s)))
                         for s in A))
        g=graph(A)
        bucket=self.buckets.setdefault(key,[])
        if any(nx.is_isomorphic(g,h) for h in bucket): return
        bucket.append(g)
        self.items.append((A,tag))

def orbit_reps(A,allowed):
    g=graph(A)
    maps=[tuple(1<<f[i] for i in range(len(A)))
          for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen=set()
    for s,on in enumerate(allowed):
        if on and s not in seen:
            inds=list(bits(s))
            seen.update(sum(p[i] for i in inds) for p in maps)
            yield s

pairs=list(combinations(range(5),2))
P=tuple(sum(1<<j for j,b in enumerate(pairs) if set(a).isdisjoint(b)) for a in pairs)
parents=Reps()
for a in orbit_reps(P,rows(P)):
    B=grow(P,a)
    for b in orbit_reps(B,rows(B)):
        A=grow(B,b)
        if next(components(A,4095))!=4095 or max(map(int.bit_count,A))>10: continue
        if escapes(A,4095): parents.add(A,("P",a,b))
for i,A in enumerate([
    (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
    (674,2309,1546,2196,808,3089,3968,1097,1106,85,484,106),
    (674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106),
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
    (354,1541,2314,596,1320,2577,3081,3840,149,170,210,228)]):
    parents.add(A,("M",i))
assert len(parents.items)==15
res=Reps()
ledger=Counter()
for A,tag in parents.items:
    for s in orbit_reps(A,rows(A)):
        if not s: continue
        B=grow(A,s)
        if max(map(int.bit_count,B))>9: continue
        ledger["P6free_rooted_extensions"]+=1
        if not escapes(B,8191): continue
        ledger["two_cop_evasion_rooted_extensions"]+=1
        res.add(B,tag+(s,))
print("Delta=9 |R|=13; parent and residual isomorphism classes",
      len(parents.items),len(res.items),dict(ledger),flush=True)

hist=Counter()
livegraphs=[]
for R,tag in res.items:
    ok=rows(R,True)
    viable=[]
    legal=hard=0
    for s,on in enumerate(ok):
        if not on or not s or s.bit_count()>=9 or any(R[i].bit_count()>=9 for i in bits(s)):
            continue
        legal+=1
        if all(one_win(R,c) for c in components(R,8191^s)): continue
        hard+=1
        if escapes(grow(R,s),8191): viable.append(s)
    hist[len(viable)]+=1
    ledger["legal_nonempty_rows"]+=legal
    ledger["survive_second_stationary_cop"]+=hard
    if viable:
        livegraphs.append((tag,viable))
print("one-row survivor histogram",sorted(hist.items()),"ledger",dict(ledger))
print("positive residuals: append masks to P or to previous turn's M[0..4]",livegraphs)
```
