```python
from math import comb, gcd, isqrt, log2
from functools import lru_cache
from time import monotonic
from itertools import product
import numpy as np

# The unknown additive shells form ONE interval [a,b): the outer prefix
# and the central block are both known. Peel either end, or both at once.
# This lets a prime below n/2 sieve an outer shell and a central shell in
# the same join. All joins use the exact lattice of the remaining interval.
def merge(U,V):
    g,b,c = U
    a,y,e = V
    if not g: return V
    if not a: return U
    h = gcd(g,a)
    A,G = a//h,g//h
    C = gcd(G*c,A*e,G*A*(y-b))
    B = b+(pow(A,-1,G) if G>1 else 0)*A*(y-b)
    return h,B%C if C else B,C

def member(U,x,y):
    g,b,c = U
    if not g: return x==y==0
    return x%g==0 and ((y-b*x)%(g*c)==0 if c else y==b*x)

def setup(n):
    C = []
    a = 1
    for d in range(n//2+1):
        x = 2*d-n
        v = a*(x if n%2 else 1)
        C.append((v,v*x*x))
        a = -a*(n-d)//(d+1)
    H = len(C)
    size = 1<<(H-1).bit_length()
    tree = [(0,0,0)]*(2*size)
    for i,(v,w) in enumerate(C):
        tree[size+i] = (abs(v),w//v,0)
    for i in reversed(range(1,size)):
        tree[i] = merge(tree[2*i],tree[2*i+1])
    @lru_cache(maxsize=24000)
    def interval(a,b):
        u,v = a+size,b+size
        T = (0,0,0)
        while u<v:
            if u&1:
                T = merge(T,tree[u])
                u += 1
            if v&1:
                v -= 1
                T = merge(T,tree[v])
            u //= 2
            v //= 2
        return T
    return C,interval

def tritsum(z,m):
    big = len(z)*2*m >= 1<<62
    a = np.empty(3**len(z),dtype=object if big else np.int64)
    a[0] = 0
    h = 1
    for v in z:
        a[h:2*h] = a[:h]+v
        a[2*h:3*h] = a[:h]+2*v
        h *= 3
    return a%m

def partial(cols,w,x,y):
    for u,v in cols:
        w,d = divmod(w,3)
        if d:
            x += d*u
            y += d*v
        if not w: break
    return x,y

def step(cols,L,states,cap=30000):
    K,N = len(cols),len(states)
    if N*3**K<=1500 or not L[0]*L[2]:
        if N*3**K>200000: return None
        return [(u,v) for x,y in states for i in range(3**K)
                if member(L,*(uv:=partial(cols,i,x,y))) for u,v in [uv]]
    k = max(0,min(K,round((K-log2(N)/log2(3))/2)))
    if 3**(K-k)>1800000 or N*3**k>3500000: return None
    g,b,c = L
    forms = []
    for j,m in enumerate((g,g*c)):
        z = [v-b*u if j else u for u,v in cols]
        ss = [v-b*u if j else u for u,v in states]
        G = gcd(m,*z)
        if any(v%G for v in ss):
            states = [state for state,v in zip(states,ss) if v%G==0]
            if not states: return []
            return step(cols,L,states,cap)
        m //= G
        if m>1:
            forms.append((m,[v//G%m for v in z],[v//G%m for v in ss]))
    right = np.zeros(3**(K-k),dtype=np.int64)
    leftparts = []
    for m,z,ss in forms:
        base = min(m,1<<30)
        right = right*base+np.asarray(tritsum(z[k:],m)%base,dtype=np.int64)
        leftparts.append((m,base,tritsum([(-v)%m for v in z[:k]],m),ss))
    order = np.argsort(right,kind="stable")
    right = right[order]
    out = set()
    seen = 0
    bs = max(1,32768//(3**k))
    for j in range(0,len(states),bs):
        block = states[j:j+bs]
        want = np.zeros((len(block),3**k),dtype=np.int64)
        for m,base,la,ss in leftparts:
            offs = np.array([(-x)%m for x in ss[j:j+bs]],
                            dtype=object if m>=1<<61 else np.int64)[:,None]
            want = want*base+np.asarray((la[None,:]+offs)%m%base,dtype=np.int64)
        want = want.ravel()
        lo = np.searchsorted(right,want)
        ok = np.flatnonzero(right[np.minimum(lo,len(right)-1)]==want)
        hi = np.searchsorted(right,want[ok],"right")
        seen += int(np.sum(hi-lo[ok]))
        if seen>cap*3: return None
        for ix,end in zip(ok,hi):
            ib,lw = divmod(int(ix),3**k)
            for rw in order[lo[ix]:end]:
                v = partial(cols,lw+int(rw)*3**k,*block[ib])
                if member(L,*v):
                    out.add(v)
                    if len(out)>cap: return None
    return list(out)

def solve(C,interval,s,b,budget,verbose=False):
    # Condition on s being the minimum, rather than carrying the zero
    # solution as a baseline. No witness is inferred from this projection.
    x,y = C[s]
    states = [(x,y),(2*x,2*y)]
    a = s+1
    history = []
    peak = 2
    while states and monotonic()<budget:
        L = interval(a,b)
        states = list(set((x,y) for x,y in states if member(L,x,y)))
        if not states: break
        if a==b: return "projected solution",history,peak
        N = len(states)
        opts = []
        # Construct the lattice of the unpeeled core just once, then add
        # columns back. All candidate cuts use at most 26 ternary shells.
        lim = min(b-a,26)
        while lim and N*3**lim>3500000*1800000:
            lim -= 1
        g,_,c = L
        for i in range(lim+1):
            jmax = lim-i
            U = interval(a+i,b-jmax)
            for j in range(jmax,-1,-1):
                K = i+j
                if K:
                    gain = (log2((U[0]//g)*((U[0]*U[2])//(g*c)))
                            if U[2] and c else 1e5)
                    pred = log2(N)+K*log2(3)-gain
                    if gain and pred<16:
                        # When several indices tie, prefer a cheap strong
                        # constraint over enumerating a wide redundant cut.
                        score = (max(0,pred-1)+0.40*K, pred, K)
                        opts.append((score,i,j,U))
                if j:
                    v,w = C[b-j]
                    U = merge(U,(abs(v),w//v,0))
        progressed = False
        for score,i,j,U in sorted(opts,key=lambda o:o[0])[:16]:
            cols = C[a:a+i]+(C[b-j:b] if j else [])
            nxt = step(cols,U,states)
            if nxt is not None:
                history.append((a,b,i,j,len(nxt)))
                peak = max(peak,len(nxt))
                a,b,states = a+i,b-j,nxt
                progressed = True
                break
        if not progressed: return "resource limit",history,peak
    return ("excluded" if not states else "time limit"),history,peak

# Bounds and direction of both-end peeling checked against all ternary words
# on small grids, including deliberately shortened central blocks.
for n in (15,18,21):
    C,I = setup(n)
    for b in (len(C)-2,len(C)):
        feasible = set()
        for v in product(range(3),repeat=b):
            if any(v) and all(sum(d*c[j] for d,c in zip(v,C))==0 for j in (0,1)):
                feasible.add(next(i for i,d in enumerate(v) if d))
        for s in range(b):
            status,_,_ = solve(C,I,s,b,monotonic()+3)
            assert status==("projected solution" if s in feasible else "excluded")
        print("two-ended ternary control",n,b,"feasible minima",sorted(feasible),flush=True)

n = 8225
C,I = setup(n)
groups = [(233,237),(437,441),(815,815),(833,833),(943,947),(1279,1283),
          (1705,1709),(2245,2247),(2447,2451),(2603,2609),(2669,2669),(3079,3082)]
start = monotonic()
left = []
for s,e in groups:
    result = []
    for d in range(s,e+1):
        if monotonic()-start>235:
            left.append(d)
            result.append((d,"unvisited"))
            continue
        st,hist,peak = solve(C,I,d,4073,min(start+235,monotonic()+8))
        if st!="excluded": left.append(d)
        result.append((d,st,len(hist),peak,hist[-2:]))
    print("minimum range",s,e,result,"elapsed",round(monotonic()-start,2),flush=True)
print("remaining first occupied depths",left,"count",len(left),flush=True)
```
