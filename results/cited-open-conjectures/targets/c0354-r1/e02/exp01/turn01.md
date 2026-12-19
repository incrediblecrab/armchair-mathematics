```python
from math import comb
from time import monotonic
import numpy as np

def K(m, t):
    r = m - (m-t) % 2
    return (1 << (m-r)) * sum(comb(r,j) for j in range((r+t)//2,r+1))

def graph_size(n,p,q):
    return sum(comb(n,min(k-p,n-q-k)) for k in range(p,n-q+1))

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def indices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def experiment(n,p,q,seconds):
    products = [K(m,p)*K(n-m,q) for m in range(p,n-q+1)]
    P = max(products)
    m = p + products.index(P)
    rank = np.zeros(1<<n,dtype=np.int16)
    peak = np.zeros_like(rank)
    for i in range(1,n+1):
        h = 1 << (i-1)
        rank[h:2*h] = rank[:h]+1
        peak[h:2*h] = np.maximum(peak[:h],2*rank[h:2*h]-i)
    V = np.flatnonzero(peak >= np.maximum(p,q+2*rank-n))
    k = rank[V]
    for j in range(p,n-q+1):
        assert np.count_nonzero(k==j) == comb(n,min(j-p,n-q-j))
    N = len(V)
    assert N == graph_size(n,p,q)
    pref = np.zeros((N,n+1),dtype=np.int16)
    for i in range(n):
        pref[:,i+1] = pref[:,i]+((V>>i)&1)
    suf0 = np.arange(n,-1,-1) - k[:,None] + pref
    one = [[bits(pref[:,i]>=h) for h in range(n+p+1)] for i in range(n+1)]
    zero = [[bits(suf0[:,i]>=h) for h in range(n+q+1)] for i in range(n+1)]
    groups = {}
    rows = []
    for v,(j,f) in enumerate(zip(k.tolist(),pref.tolist())):
        red = blue = 0
        for i,a in enumerate(f):
            red |= one[i][p+i-a]
            blue |= zero[i][q+j-a]
        row = red & blue
        assert (row>>v)&1
        rows.append(row)
        groups.setdefault(row,[]).append(v)

    r = m-(m-p)%2
    t = n-m-(n-m-q)%2
    prod = bits((pref[:,r]>=(r+p)//2) & (suf0[:,n-t]>=(t+q)//2))
    assert prod.bit_count()==P and all(prod & ~rows[v] == 0 for v in indices(prod))

    if (n,p,q)==(8,2,2):
        words = list(map(int,V))
        for v,b in enumerate(words):
            shifts = [c for c in range(1<<n) if c.bit_count()==b.bit_count()
                      and all((c & ((1<<i)-1)).bit_count() >= int(pref[v,i]) for i in range(1,n+1))]
            direct = sum(1<<u for u,a in enumerate(words)
                         if all((a&c).bit_count()>=p and (a|c).bit_count()<=n-q for c in shifts))
            assert direct == rows[v]

    classes = sorted(groups,key=lambda row:(-len(groups[row]),-row.bit_count(),groups[row][0]))
    C = len(classes)
    reps = np.array([groups[row][0] for row in classes])
    w = [len(groups[row]) for row in classes]
    adj = [bits(np.unpackbits(np.frombuffer(row.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                              bitorder="little")[reps]) for row in classes]
    full = (1<<C)-1
    bad = [full ^ a for a in adj]
    planes = [sum(1<<i for i,v in enumerate(w) if (v>>j)&1)
              for j in range(max(w).bit_length())]
    def weight(s):
        return sum((s&mask).bit_count()<<j for j,mask in enumerate(planes))
    # In a maximal clique, selecting u forces every v with N[u] contained in N[v].
    drop = [sum(1<<u for u in indices(a) if not (adj[u] & ~a)) for a in adj]
    nodes = 0
    deadline = monotonic()+seconds

    def search(s):
        nonlocal nodes
        nodes += 1
        if nodes % 32 == 1 and monotonic()>deadline:
            raise TimeoutError
        if weight(s)<=P:
            return None
        # Each color is pairwise incompatible; its first class has maximum weight.
        pending,cap = s,0
        while pending:
            cap += w[(pending & -pending).bit_length()-1]
            if cap>P:
                break
            pool = pending
            while pool:
                b = pool & -pool
                pending ^= b
                pool &= bad[b.bit_length()-1]
        else:
            return None
        best = (-1,-1)
        branch = None
        for v in indices(s):
            loss = s & bad[v]
            if not loss:
                continue
            omit = s & drop[v]
            a,b = weight(loss),weight(omit)
            score = (min(a,b),max(a,b))
            if score>best:
                best = score
                branch = (s ^ loss,s ^ omit) if a<=b else (s ^ omit,s ^ loss)
        if branch is None:
            return s
        for child in branch:
            hit = search(child)
            if hit is not None:
                return hit
        return None

    try:
        hit = search(full)
    except TimeoutError:
        print((n,p,q),"V/classes/P",N,C,P,"UNKNOWN nodes",nodes,flush=True)
        return False
    if hit is None:
        print((n,p,q),"V/classes/P",N,C,P,"EXCLUDED nodes",nodes,flush=True)
        return False

    F = [int(V[v]) for u in indices(hit) for v in groups[classes[u]]][:P+1]
    def count_factor(d,h):
        active = d-(d-h)%2
        mask = (1<<active)-1
        return sum(2*(x&mask).bit_count()>=active+h for x in range(1<<d))
    split_check = [count_factor(d,p)*count_factor(n-d,q) for d in range(p,n-q+1)]
    lo = min((a&b).bit_count() for i,a in enumerate(F) for b in F[i:])
    hi = max((a|b).bit_count() for i,a in enumerate(F) for b in F[i:])
    assert split_check==products and len(set(F))>max(split_check) and lo>=p and hi<=n-q
    print("HIT",(n,p,q),"split products",split_check,"size/min intersection/max union",len(F),lo,hi)
    print("Words, coordinate 1 first:",[format(a,f"0{n}b")[::-1] for a in F],flush=True)
    return True

cases = sorted((graph_size(p+q+s,p,q),p+q+s,p,q)
               for s in range(4,10)
               for p,q in [(2,2),(2,3),(2,4),(3,3),(2,5),(3,4),(4,4)]
               if graph_size(p+q+s,p,q)<=2250)
start = monotonic()
for _,n,p,q in cases:
    if monotonic()-start>235:
        print("Batch time limit; remaining instances not tested.",flush=True)
        break
    if experiment(n,p,q,4):
        break
```
