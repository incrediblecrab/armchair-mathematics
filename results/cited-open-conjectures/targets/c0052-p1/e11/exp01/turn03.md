```python
from collections import Counter
from functools import cache
from math import gcd

# F[k] records nonroot ee=k, by floor(oe/2), with z=1.
# At size n, nonroot oe has parity n, and root parity is (n-k) mod 2.
def trim(c):
    j = len(c)
    while j and not c[j-1]:
        j -= 1
    return tuple(c[:j])

def add(*rows):
    c = [0]*max(map(len,rows), default=0)
    for row in rows:
        for j,h in enumerate(row):
            c[j] += h
    return trim(c)

def shift(c,d):
    return (0,)*d+c if c else ()

def scale(c,v):
    return trim([v*h for h in c])

def row(F,k):
    return F[k] if 0 <= k < len(F) else ()

def D(n,F):
    # Nonroot insertion only, calculated directly on (k,2j+e,n-k-2j-e).
    e = n%2
    G = [[0]*(n//2+2) for _ in range(n+2)]
    for k,f in enumerate(F):
        for j,h in enumerate(f):
            b,c = 2*j+e,n-k-2*j-e
            if k:
                G[k-1][j+e] += k*h
            if b:
                G[k+1][(b-1)//2] += b*h
            if c:
                G[k+1][j+e] += c*h
    return tuple(map(trim,G))

def singleton(n,F):
    G = D(n,F)
    return tuple(add(g,shift(row(F,k),n%2)) for k,g in enumerate(G))

def doubleton(n,F):
    # Twice the zero-root-child case is D^2+K, K=sum D^2(v)*partial_v.
    DD = D(n+1,D(n,F))
    DF = D(n,F)
    C = [[],[],[]]
    for k,g in enumerate(DD):
        f = row(F,k)
        h = [0]*(len(f)+1)
        for j,m in enumerate(f):
            b = 2*j+n%2
            h[j] += (k+b)*m
            h[j+1] += (n-b)*m
        num = add(g,h,scale(row(F,k-2),n-k+2))
        assert all(v%2==0 for v in num)
        C[0].append(tuple(v//2 for v in num))
        C[1].append(add(shift(row(DF,k),(n+1)%2),row(F,k-1)))
        C[2].append(shift(f,1))
    G = tuple(add(*rr) for rr in zip(*C))
    # Independent row form: 2 T2 = T1^2 + K + xz + y^2.
    SS = singleton(n+1,singleton(n,F))
    for k,g in enumerate(G):
        f = row(F,k)
        h = [0]*(len(f)+1)
        for j,m in enumerate(f):
            b = 2*j+n%2
            h[j] += (k+b)*m
            h[j+1] += (n-b+1)*m
        assert scale(g,2)==add(SS[k],h,row(F,k-1),scale(row(F,k-2),n-k+2))
    return G,C

def prim(c):
    return tuple(h//gcd(*c) for h in c) if c else ()

@cache
def rem(f,g):
    # A positive multiple of the ordinary remainder, primitive with its sign.
    h = list(f)
    while len(h)>=len(g):
        v = h[-1]
        l = abs(g[-1])
        a = v if g[-1]>0 else -v
        d = len(h)-len(g)
        h = [l*b for b in h]
        for j,c in enumerate(g):
            h[d+j] -= a*c
        h = list(trim(h))
        if h:
            q = gcd(*h)
            h = [b//q for b in h]
    return tuple(h)

def variation(s):
    return sum(a!=b for a,b in zip(s,s[1:]))

@cache
def realcount(f):
    if len(f)<=1:
        return 0
    seq = [f,prim(tuple(j*f[j] for j in range(1,len(f))))]
    while True:
        r = rem(seq[-2],seq[-1])
        if not r:
            break
        seq.append(tuple(-v for v in r))
    sg = [1 if g[-1]>0 else -1 for g in seq]
    sm = [s*(-1)**(len(g)-1) for s,g in zip(sg,seq)]
    return variation(sm)-variation(sg)+realcount(prim(seq[-1]))

@cache
def oriented(f,g):
    # If degrees differ, f surrounds g. If equal, f has the leftmost root.
    if len(f)-len(g) not in (0,1):
        return False
    equal = len(f)==len(g)
    while len(g)>1:
        h = rem(f,g)
        if not h:
            return realcount(g)==len(g)-1
        if not equal:
            h = tuple(-v for v in h)
        if h[-1]<=0 or len(h)!=len(g)-1:
            return False
        f,g,equal = g,h,False
    return True

def relation(a,b):
    a,b = prim(a),prim(b)
    x,y = oriented(a,b),oriented(b,a)
    return "both" if x and y else "a first" if x else "b first" if y else "FAIL"

stats, failures = Counter(), {}
def record(key,a,b,w,k):
    if not a or not b:
        return
    r = relation(a,b)
    stats[key,r] += 1
    if r=="FAIL" and key not in failures:
        failures[key]=(w,k,a,b)
        print("first",key,"failure: word, nonroot k (or slice i), rows:",
              failures[key],flush=True)

layers = [{():((1,),)}]
for n in range(1,16):
    layer = {}
    for r in (1,2):
        if r>n:
            continue
        for u,F in layers[n-r].items():
            w = u+(r,)
            if r==1:
                G = singleton(n-1,F)
            else:
                G,C = doubleton(n-2,F)
            layer[w] = G
            for k,g in enumerate(G):
                if not g:
                    continue
                for d in (1,2):
                    record(("neighbors",k%2,d),g,row(G,k+d),w,k)
            for i in range(n//2+1):
                kE,kO = (2*i,2*i+1) if n%2==0 else (2*i-1,2*i)
                E,O = row(G,kE),row(G,kO)
                record(("actual pair",n%2),E,O,w,i)
                h = add(E,O)
                if h:
                    nr = realcount(prim(h))
                    assert nr==len(h)-1,(w,i,h,nr)
                    stats["full slices","tested"] += 1
                    stats["full roots","with multiplicity"] += nr
                if r==2:
                    for case in ("even","odd","total"):
                        rows = [(row(B,kE) if case=="even" else row(B,kO)
                                 if case=="odd" else add(row(B,kE),row(B,kO))) for B in C]
                        for a,b in ((0,1),(1,2),(0,2)):
                            record(("case order",case,a,b),rows[a],rows[b],w,i)
    layers.append(layer)
    if n>=2:
        layers[n-2] = {}
    print("finished size",n,"words",len(layer),flush=True)
print("exact signed-remainder outcomes")
for key in sorted({k for k,_ in stats},key=str):
    print(key,{s:v for (k,s),v in stats.items() if k==key})
```
