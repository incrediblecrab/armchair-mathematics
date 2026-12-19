```python
import itertools, random
import numpy as np

# Test the keyed slope even when translations are completely free.
# Fix anchor images 0,1,2. Two disjoint input lines A,B are mapped
# bijectively to parallel output lines; translate outputs separately
# on A and B. These are even changes invisible to all three moments.
X = list(range(25))
def add(x,y):
    return (x%5+y%5)%5 + 5*((x//5+y//5)%5)
def neg(x):
    return (-x%5)%5 + 5*((-(x//5))%5)
def sub(x,y):
    return add(x,neg(y))
def mul(x,y):
    a,b,c,d=x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)
def lines(d):
    return sorted({tuple(sorted(add(x,mul(k,d)) for k in range(5))) for x in X}
                  - {L for L in ()})
def free_lines(d):
    return [L for L in lines(d) if not set(L)&{0,1,2}]
def digs(xs):
    return [v for x in xs for v in (x%5,x//5)]
W = [[x,mul(x,x),mul(x,mul(x,x))] for x in X]
C = np.array([[digs([mul(w,y) for w in W[x]]) for y in X] for x in X],
             dtype=np.int16)
digits = np.array(list(itertools.product(range(5),repeat=6)),dtype=np.int16)
alive = np.arange(1,15625)
rad = np.array([3125,625,125,25,5,1],dtype=np.int32)
rr = random.Random(48411)
directions = [1,5,6,7,8,9]
for case in range(40):
    d,e = rr.choice(directions),rr.choice(directions)
    A,B = rr.sample(free_lines(d),2)
    U,V = rr.sample(free_lines(e),2)
    q = {0:0,1:1,2:2, **dict(zip(A,rr.sample(U,5))), **dict(zip(B,rr.sample(V,5)))}
    I = sorted(set(X)-q.keys())
    J = sorted(set(X)-set(q.values()))
    q.update(zip(I,J))
    assert len(I)==12 and sorted(q.values())==X
    for L in (A,B):
        assert np.all(C[list(L),e].sum(axis=0)%5==0)

    # After the mixed row difference only the 25 swaps A x B survive.
    # Their moment increments are (a^j-b^j)*(q(b)-q(a)).
    # A character is detected iff the five signed residue counts are
    # not all equal, by the fifth cyclotomic polynomial.
    shifts,weights = [],[]
    for a,b in itertools.product(A,B):
        for da,db,sg in ((0,0,1),(e,0,-1),(0,e,-1),(e,e,1)):
            dy = sub(add(q[b],db),add(q[a],da))
            shifts.append(digs([mul(sub(u,v),dy) for u,v in zip(W[a],W[b])]))
            weights.append(sg)
    residues = (digits[alive] @ np.array(shifts,dtype=np.int16).T)%5
    weights = np.array(weights,dtype=np.int16)
    detected = np.any(np.array([(residues==i)@weights for i in range(5)])!=0,axis=0)
    if not detected.any():
        continue

    # Certify that the mixed-difference equation occurs at EVERY
    # absolute moment shift, with odd q and these exact local images.
    rng = np.random.Generator(np.random.PCG64(765401+case))
    seen = np.zeros(15625,dtype=bool)
    fixed = sorted(set(X)-set(I))
    const = C[fixed,[q[x] for x in fixed]].sum(axis=0)
    basepar = sum(q[x]>q[y] for x,y in itertools.combinations(X,2))%2
    for batch in range(128):
        p = rng.permuted(np.broadcast_to(np.array(J),(8192,12)),axis=1)
        parity = np.full(len(p),basepar,dtype=bool)
        for i,j in itertools.combinations(range(12),2):
            parity ^= p[:,i]>p[:,j]
        even = ~parity
        p[even,0],p[even,1] = p[even,1].copy(),p[even,0].copy()
        moments = (C[np.array(I)[None,:],p].sum(axis=1)+const)%5
        seen[moments@rad] = True
        if seen.all():
            break
    print("case",case,"directions",d,e,"attained",seen.sum(),
          "odd completions sampled",(batch+1)*8192,flush=True)
    if seen.all():
        alive = alive[~detected]
        print("  q =",tuple(q[x] for x in X),"A,B =",A,B,
              "remaining nontrivial frequencies",len(alive),flush=True)
    if not len(alive):
        break
print("surviving frequencies",len(alive),"first 20:",digits[alive[:20]].tolist())
if not len(alive):
    print("All 12 slope bits constant at anchors (0,1,2).",
          "Swaps avoiding anchors in any odd row with these anchors:",
          len(list(itertools.combinations(range(3,25),2))),"required per slope: 25.")
```
