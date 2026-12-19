```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from heapq import heappush, heappop
import shutil, time

start = time.monotonic()
print("optional backends:", {s: shutil.which(s) for s in
      ("4ti2-markov", "markov", "Singular", "sage")}, flush=True)

def edge(a, b):
    return (a, b) if a < b else (b, a)

def crosses(e, f):
    a,b = e
    c,d = f
    return a < c < b < d or c < a < d < b

def mul(A, B):
    C = Counter()
    for a,h in A.items():
        for b,k in B.items():
            C[tuple(x+y for x,y in zip(a,b))] += h*k
    return C

def ptolemy(N, T):
    T = tuple(T)
    n = len(T)
    zero = (0,)*n
    @lru_cache(None)
    def P(e):
        a,b = e
        if b-a in (1,N-1):
            return {zero:1}
        if e in T:
            return {tuple(int(d == e) for d in T):1}
        f = next(f for f in T if crosses(e,f))
        c,d = f
        U = mul(P(edge(a,c)),P(edge(b,d)))
        U.update(mul(P(edge(a,d)),P(edge(b,c))))
        k = T.index(f)
        return {v[:k]+(v[k]-1,)+v[k+1:]:h for v,h in U.items()}
    for a,b,c,d in combinations(range(N),4):
        lhs = mul(P((a,c)), P((b,d)))
        rhs = mul(P((a,b)), P((c,d)))
        rhs.update(mul(P((a,d)), P((b,c))))
        assert lhs == rhs
    return P

@lru_cache(None)
def triang(a,b):
    if b-a <= 1:
        return ((),)
    return tuple(tuple(sorted(L+R+(((a,k),) if k>a+1 else ())
                                +(((k,b),) if b>k+1 else ())))
                 for k in range(a+1,b) for L in triang(a,k) for R in triang(k,b))

def image(T,N,s,k):
    return tuple(sorted(edge((s*a+k)%N,(s*b+k)%N) for a,b in T))

class Limit(Exception):
    pass

def basis(polys,j,deadline):
    # Project one more exponent row at each stage. The first GB orients
    # a Markov basis downhill in that row. Its slack-homogenization is
    # then a Markov basis WITH a slack column: downhill reduction never
    # runs out of slack. A second GB eliminates slack, giving the whole
    # toric ideal for the new row, not just its integer relation lattice.
    B = 16
    mask = (1<<B)-1
    terms, groups, dup = [], [], []
    for i,F in enumerate(polys):
        seen, ids = {}, []
        for v in sorted(F):
            off = v[:j]+v[j+1:]
            if off in seen:
                dup.append(((i,v),(i,terms[seen[off]][1])))
            else:
                seen[off] = len(terms)
                ids.append(len(terms))
                terms.append((i,v))
        groups.append(ids)
    m = len(terms)
    U = [1<<(B*k) for k in range(m+1)]
    H = sum(U) << (B-1)
    def gcd(a,b):
        sel = (((H+a-b)&H)>>(B-1))*mask
        return (b&sel)|(a&~sel)
    def check():
        if time.monotonic() > deadline:
            raise Limit("time")
    def gb(inputs,weight=None):
        G, Q = [], []
        def nf(z):
            steps = 0
            while True:
                for a,b in G:
                    if ((H+z-a)&H)==H:
                        z = z-a+b
                        if z&H:
                            raise Limit("exponent guard")
                        break
                else:
                    return z
                steps += 1
                if not steps%128:
                    check()
        def add(a,b):
            if a==b: return
            if (a|b)&H: raise Limit("exponent guard")
            g = gcd(a,b)
            a,b = nf(a-g),nf(b-g)
            if a==b: return
            g = gcd(a,b)
            a,b = a-g,b-g
            delta = weight(a)-weight(b) if weight else 0
            if delta<0 or (delta==0 and a<b):
                a,b = b,a
            idx = len(G)
            if idx>2400 or len(Q)>180000:
                raise Limit("GB size")
            for k,(c,d) in enumerate(G):
                g = gcd(a,c)
                if g:
                    heappush(Q,(((a+c-g)%mask),idx,k,g))
            G.append((a,b))
        for a,b in inputs:
            check()
            add(a,b)
        count = 0
        while Q:
            _,i,k,g = heappop(Q)
            a,b = G[i]
            c,d = G[k]
            add(c-g+b,a-g+d)
            count += 1
            if not count%64: check()
        small = []
        for a,b in sorted(G):
            if all(((H+a-c)&H)!=H for c,d in small):
                small.append((a,b))
        G = small
        return [(a,nf(b)) for a,b in G]

    G = [(U[k],U[ids[0]]) for ids in groups for k in ids[1:]]
    rows = []
    for r in range(len(terms[0][1])):
        if r==j: continue
        w = [v[r] for _,v in terms]
        for ids in groups:
            lo = min(w[k] for k in ids)
            for k in ids: w[k] -= lo
        if any(w): rows.append(w)
    for w in sorted(rows,key=lambda w:(sum(w),tuple(w))):
        nz = [(B*k,x) for k,x in enumerate(w) if x]
        @lru_cache(32768)
        def wt(a):
            return sum(((a>>h)&mask)*x for h,x in nz)
        D = gb(G,wt)
        lifted = []
        for a,b in D:
            h = wt(a)-wt(b)
            assert h>=0
            if h >= 1<<(B-1): raise Limit("slack guard")
            lifted.append((a,b+h*U[m]))
        G = [(a,b) for a,b in gb(lifted) if a<U[m] and b<U[m]]
        if not G: break
    def unpack(a):
        return tuple(t for k,t in enumerate(terms) for _ in range((a>>(B*k))&mask))
    return [(unpack(a),unpack(b)) for a,b in G]+[((a,),(b,)) for a,b in dup]

def inspect(N,T,S,P,j,deadline):
    Fs = tuple(P(e) for e in S)
    moves = basis(Fs,j,deadline)
    hist = Counter()
    queried = {}
    example = None
    def fiber(side):
        powers = tuple(sum(k==i for k,v in side) for i in range(len(Fs)))
        exp = tuple(map(sum,zip(*(v for k,v in side))))
        return powers, exp[:j]+exp[j+1:], exp[j]
    for A,B in sorted(moves,key=lambda g:len(g[0])):
        powers,off,q = fiber(A)
        powers2,off2,r = fiber(B)
        assert powers==powers2 and off==off2
        jump = abs(q-r)
        hist[len(A),jump] += 1
        if jump<2: continue
        key = powers,off
        if key not in queried:
            todo = [Fs[i] for i,h in enumerate(powers) for _ in range(h)]
            axes = [i for i in range(len(T)) if i!=j]
            lo = [sum(min(v[i] for v in F) for F in todo) for i in axes]
            hi = [sum(max(v[i] for v in F) for F in todo) for i in axes]
            C = {(0,)*len(T):1}
            for F in todo:
                if time.monotonic()>deadline: raise Limit("slice time")
                lo = [s-min(v[i] for v in F) for i,s in zip(axes,lo)]
                hi = [s-max(v[i] for v in F) for i,s in zip(axes,hi)]
                C = {v:h for v,h in mul(C,F).items()
                     if all(l<=b-v[i]<=u for i,b,l,u in zip(axes,off,lo,hi))}
            row = {v[j]:h for v,h in C.items()}
            queried[key] = row
            for z in range(min(row),max(row)+1):
                if z not in row:
                    print("COUNTEREXAMPLE",N,T,S,j+1,powers,off,sorted(row.items()),
                          "move",A,B,flush=True)
                    raise SystemExit
        row = queried[key]
        assert row[q]>0 and row[r]>0
        if example is None or jump>example[0]:
            example = jump,T,S,j+1,powers,off,sorted(row.items())
    return hist,len(queried),example

N = 7
Ts = sorted(triang(0,N-1))
assert len(Ts)==len(set(Ts))==42
sym = [(s,k) for s in (1,-1) for k in range(N)]
reps = [T for T in Ts if T==min(image(T,N,s,k) for s,k in sym)]
jobs = []
for T in reps:
    stab = [(s,k) for s,k in sym if image(T,N,s,k)==T]
    Ss = [S for S in Ts if S==min(image(S,N,s,k) for s,k in stab)]
    jobs.append((T,Ss))
print("A4 pair orbits by initial seed:",[(T,len(Ss)) for T,Ss in jobs],flush=True)

for T,Ss in jobs:
    P = ptolemy(7,T)
    H, missed, best, nfib, done = Counter(), [], None, 0, 0
    for si,S in enumerate(Ss):
        for j in range(4):
            try:
                h,f,ex = inspect(7,T,S,P,j,min(start+145,time.monotonic()+3))
            except Limit as e:
                missed.append((si,j+1,str(e)))
                continue
            H.update(h); nfib+=f; done+=1
            if ex and (not best or ex[0]>best[0]): best=ex
    print("A4",T,"completed",done,"of",4*len(Ss),"move (degree,jump) histogram",
          sorted(H.items()),"long-jump fibers",nfib,"example",best,
          "missed",missed[:24],"total missed",len(missed),flush=True)

higher = [
 (9, ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8)), ((1,4),(4,7),(1,7),(2,4))),
 (10,((0,3),(3,6),(0,6),(0,2),(3,5),(6,8),(6,9)), ((1,4),(4,8),(1,8),(2,4))),
 (11,((0,4),(4,7),(0,7),(0,2),(0,3),(4,6),(7,9),(7,10)), ((1,5),(5,9),(1,9),(2,5)))]
for N,T,S in higher:
    assert not any(crosses(e,f) for e,f in combinations(T,2))
    assert not any(crosses(e,f) for e,f in combinations(S,2))
    P = ptolemy(N,T)
    print("branched",N-3,"seed",T,"factors",S,"term counts",[len(P(e)) for e in S],flush=True)
    for size in (3,4):
        H,complete,missed,nfib,best = Counter(),[],[],0,None
        for j in range(len(T)):
            if time.monotonic()>start+282: break
            try:
                h,f,ex=inspect(N,T,S[:size],P,j,min(start+282,time.monotonic()+3))
            except Limit as e:
                missed.append((j+1,str(e)))
                continue
            H.update(h); nfib+=f; complete.append(j+1)
            if ex and (not best or ex[0]>best[0]): best=ex
        print("factors",size,"completed directions",complete,"limits",missed,
              "move histogram",sorted(H.items()),"long-jump fibers",nfib,
              "example",best,flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
