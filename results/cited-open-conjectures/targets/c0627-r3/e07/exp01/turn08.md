```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
ALL = (1 << 64) - 1
LOW = [sum(1 << x for x in range(64) if not x & (1 << j)) for j in range(6)]
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def shift(s,x):
    if s == 0 or s == ALL:
        return s
    while x:
        b = x & -x
        l = LOW[b.bit_length()-1]
        s = ((s & l) << b) | ((s & (ALL ^ l)) >> b)
        x ^= b
    return s
def guaranteed(n):
    return n//4-1 if n>=20 and n%4==0 else max(0,(n-8+3)//4)

def roots(m):
    R = {}
    for rep in (1,2,3):
        n = m-rep+1
        for r in range(1,min(6,n-1)+1):
            if comb(n,2)>2**r-1: continue
            frame = [0]+[1<<i for i in range(r)]
            for ext in combinations(sorted(set(range(1<<r))-set(frame)),n-r-1):
                S = frame+list(ext)
                if len({x^y for x,y in combinations(S,2)})!=comb(n,2): continue
                assert len(ext)<=1
                circuit=set()
                if ext:
                    v=ext[0]
                    circuit={v}|{1<<i for i in range(r) if v&(1<<i)}
                    if len(circuit)%2: circuit.add(0)
                for z in S if rep>1 else [0]:
                    key=(rep,r,len(circuit),z in circuit if rep>1 else False)
                    R.setdefault(key,(tuple(S+[z]*(rep-1)),r,circuit))
    return R

def group(A,r,circuit):
    S=sorted(set(A))
    cells={}
    for v in S:
        cells.setdefault((A.count(v),v in circuit),[]).append(v)
    gens=[]
    for cell in cells.values():
        for a,b in zip(cell,cell[1:]):
            def f(x): return b if x==a else a if x==b else x
            g=[0]
            for i in range(6):
                col=f(1<<i)^f(0) if i<r else 1<<i
                g += [x^col for x in g]
            assert all(g[x]^f(0)==f(x) for x in S)
            gens.append(Permutation(g))
    for j in range(r,6):
        for i in range(6):
            if i!=j:
                gens.append(Permutation([x^((1<<i) if x&(1<<j) else 0)
                                         for x in range(64)]))
    return PermutationGroup(gens or [Permutation(list(range(64)))])

@lru_cache(maxsize=30000)
def layers(A,C):
    D=[1]+[0]*20
    for v,w in [(v,1) for v in A]+[(v,2) for v in C]:
        for k in range(20,w-1,-1):
            D[k] |= shift(D[k-w],v)
    return D

nodes=0
def check():
    if monotonic()>deadline: raise TimeoutError
def can_match(A,C,d,h):
    global nodes
    D=layers(A,C)
    T=[]
    for j in range(h+1):
        block=0
        if not j%2:
            for w in (4,12,20):
                if w>=j: block |= D[w-j]
            if j%4==2: block=shift(block,d)
        T.append(ALL^block)
    if not T[0]&1: return False
    def take(L,x):
        return [v & shift(w,x) for v,w in zip(L,L[1:])]
    def search(L,candidates,k):
        global nodes
        nodes+=1
        if nodes%4096==0: check()
        if k==0: return True
        candidates &= L[1]
        if k==1: return bool(candidates)
        if candidates.bit_count()<k or (L[2]&~1).bit_count()<comb(k,2):
            return False
        while candidates.bit_count()>=k:
            b=candidates & -candidates
            candidates ^= b
            if search(take(L,b.bit_length()-1),candidates,k-1): return True
        return False

    trials=[]
    L=T
    for rep in range(1,min(3,h)+1):
        if not L[1]&1: break
        L=take(L,0)
        if h-rep+1<=9: trials.append((L,h-rep))
    return any(search(L,ALL^1,k) for L,k in reversed(trials))

def feasible(A,d,h,u,H):
    def rec(C,H):
        check()
        if not can_match(A,C,d,h): return False
        if len(C)==u: return True
        # Choose the least point in the union of the orbits of the
        # desired next labels. Its stabilizer can only shrink these
        # orbits, so later choices can be made in increasing order.
        last=C[-1] if C else -1
        return any(rec(C+(v,),H.stabilizer(v) if len(C)+1<u else H)
                   for v in sorted(min(o) for o in H.orbits()) if v>last)
    return rec((),H)

spaces={frozenset([0])}
front=spaces.copy()
while front:
    more=set()
    for H in front:
        for x in range(1,64):
            if x not in H: more.add(H|frozenset(v^x for v in H))
    front=more-spaces
    spaces |= front
cuts=sorted([tuple(x for x in H if x) for H in spaces if len(H)>1],
            key=lambda H:-len(H))
def cut(U,n):
    for H in cuts:
        c=64//(len(H)+1)
        q,r=divmod(n,c)
        need=c*comb(q,2)+r*q
        got=sum(U[d] for d in H)
        if got<need: return ("cosets",len(H)+1,got,need)
    # With all h(d)<=H, Parseval and the sum of deficiencies
    # constrain all 63 nonprincipal Walsh squares simultaneously.
    H=max(U)
    E=63*H-comb(n,2)
    target=64*n-n*n
    sq=[v*v for v in range(0,n+1,2) if abs(v*v-(n-2*H))<=2*E]
    reach=1
    lim=(1<<(target+1))-1
    for _ in range(63):
        nxt=0
        for s in sq: nxt |= reach<<s
        reach=nxt&lim
    if not (reach>>target)&1: return ("Parseval",H,E,target)
    return None

for m in (8,7,6,5):
    n=42-2*m
    R=roots(m)
    print("m",m,"affine pair roots",len(R),flush=True)
    total=Counter()
    for key,(A,r,circuit) in sorted(R.items()):
        G=group(A,r,circuit)
        orbs=sorted([sorted(o) for o in G.orbits() if 0 not in o],
                    key=lambda o:-len(o))
        cap=9 if m//2+guaranteed(n-20)>=4 else 10
        U=[0]+[cap]*63
        history={o[0]:[] for o in orbs}
        stabs={o[0]:G.stabilizer(o[0]) for o in orbs}
        failure=None
        skipped=[]
        critical={8:6,7:6,6:8,5:9}[m]
        order=[critical]+[h for h in range(cap,2,-1) if h!=critical]
        root_start=monotonic()
        # A timeout never lowers any bound. Limit individual calls
        # rather than discarding all later symmetry types.
        for h in order:
            u=guaranteed(n-2*h)
            for o in orbs:
                d=o[0]
                if U[d]<h or any(h0>=h and u0>=u for h0,u0 in history[d]): continue
                if monotonic()-root_start>13 or monotonic()-start>267:
                    skipped.append((h,d))
                    continue
                deadline=min(start+267,root_start+13,monotonic()+2.3)
                try:
                    yes=feasible(A,d,h,u,stabs[d])
                except TimeoutError:
                    skipped.append((h,d))
                    continue
                if yes:
                    history[d].append((h,u))
                else:
                    for v in o: U[v]=h-1
                    failure=cut(U,n)
                    if failure: break
            if failure: break
        total["excluded" if failure else "not excluded"]+=1
        print("  root",key,"A",A,"upper-bound histogram",dict(sorted(Counter(U[1:]).items())),
              "cut",failure,"unresolved calls",len(skipped),
              "sec",round(monotonic()-start,1),flush=True)
        if monotonic()-start>267: break
    print("m",m,"totals",dict(total),"nodes",nodes,flush=True)
    layers.cache_clear()
    if monotonic()-start>267: break
```
