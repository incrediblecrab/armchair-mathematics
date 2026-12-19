```python
from pathlib import Path
import pickle
from collections import Counter, defaultdict
from math import lcm
import numpy as np
import sympy as sp

with Path("leech224-cache.pkl").open("rb") as f:
    gens, rows, words, B, T, types, lifts = pickle.load(f)

I = np.eye(24, dtype=np.int64)
U = 8*I
bit = np.arange(24, dtype=np.int64)
wt = 1 << bit
def bits(w):
    return (w >> bit) & 1
def mul(A,B):
    return (A @ B)//8
def monomial(p,s):
    return (1-2*bits(s))[:,None]*U[np.argsort(p)]
def fixed(A):
    V = T @ A @ B
    assert not (V % 64).any()
    images = wt @ ((V//64)&1)
    piv = {}
    basis = []
    for j,u in enumerate(images):
        v,x = int(u)^(1<<j),1<<j
        while v and v.bit_length() in piv:
            t,a = piv[v.bit_length()]
            v,x = v^t,x^a
        if v:
            piv[v.bit_length()] = v,x
        else:
            basis.append(x)
    ix = np.zeros(1<<len(basis),dtype=np.int32)
    for j,x in enumerate(basis):
        ix[1<<j:2<<j] = ix[:1<<j]^x
    return tuple(map(int,np.bincount(types[ix],minlength=5)[[2,3,4]]))

tetrad = 15
sextet = [tetrad]+[w^tetrad for w in words if w.bit_count()==8 and w&tetrad==tetrad]
assert len(sextet)==6 and sum(sextet)==(1<<24)-1
S = -U.copy()
for w in sextet:
    v = bits(w)
    S += 4*np.outer(v,v)
S[:4] *= -1
assert np.array_equal(S@S.T,64*I) and not (T@S@B % 64).any()
assert not np.array_equal(abs(S).max(axis=1),np.full(24,8))

# The 12 traces determine the characteristic polynomial: Co0 is in SO(24).
def shape(A):
    P = A
    traces = []
    for j in range(1,13):
        traces.append(int(np.trace(P))//8)
        if j < 12:
            P = mul(P,A)
    traces = tuple(traces)
    neg = tuple((-t if j%2==0 else t) for j,t in enumerate(traces))
    return (neg,-A) if neg>traces else (traces,A)

x=sp.Symbol("x")
def label(tr):
    cs=[1]
    for k in range(1,13):
        a=-sum(cs[k-i]*tr[i-1] for i in range(1,k+1))
        assert not a%k
        cs.append(a//k)
    poly=sp.Poly.from_list(cs+cs[-2::-1],gens=x)
    cyc={}
    for n in range(1,161):
        if 24 % 2 == 0 and sp.totient(n)<=24:
            q=sp.Poly(sp.cyclotomic_poly(n,x),x)
            while poly.degree()>=q.degree() and poly.rem(q).is_zero:
                cyc[n]=cyc.get(n,0)+1
                poly=poly.exquo(q)
    assert poly==sp.Poly(1,x)
    return tuple(sorted(cyc.items()))

stored={}
frames=defaultdict(int)
for p,s,f,m in lifts:
    tr,A=shape(monomial(p,s))
    key=(tr,f)
    stored[key]=A
    frames[key]+=m/f[2]
print("Frame-hitting signatures:",len(stored),flush=True)

rng=np.random.default_rng(224)
P=tuple(range(24))
moves=[monomial(p,0) for p in gens]
def discover(A):
    tr,A=shape(A)
    f=fixed(A) if tr!=(24,)*12 else (98280,8386560,8292375)
    key=(tr,f)
    if key not in stored:
        stored[key]=A
        return True
    return False

# Include powers of every newly observed signature, even if the power is rare.
expanded=set()
def powers(A):
    P=A.copy()
    for k in range(1,161):
        if np.array_equal(P,U) or np.array_equal(P,-U):
            return
        discover(P)
        P=mul(P,A)
    raise ValueError("unexpected projective order")

A=U.copy()
for j in range(8500):
    for k in range(3):
        A=mul(A,moves[int(rng.integers(3))])
    A=(1-2*bits(words[int(rng.integers(4096))]))[:,None]*A
    A=mul(S,A)
    tr,A=shape(A)
    f=fixed(A) if tr!=(24,)*12 else (98280,8386560,8292375)
    key=(tr,f)
    stored.setdefault(key,A.copy())
    if key not in expanded:
        powers(A)
        expanded.add(key)

order={}
for tr,f in stored:
    if tr not in order:
        order[tr]=label(tr)
print("All signatures:",len(stored),"; distinct characteristic-polynomial pairs:",len(order))
for (tr,f),A in sorted(stored.items(),key=lambda z:(lcm(*(k for k,e in order[z[0][0]])),order[z[0][0]],z[0][1])):
    if f[2]==0:
        print("frameless",order[tr],"fixed",f,
              "cyclic rank",sum(int(sp.totient(k)) for k,e in order[tr]))
with Path("co1-224-signatures.pkl").open("xb") as file:
    pickle.dump((stored,frames,order,S),file,protocol=5)
```
