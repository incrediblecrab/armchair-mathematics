```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import comb, lcm
import time

# Test all sizes, not just dense families, in the unrestricted subcase
# with one member A off a middle layer. Complement to take the bulk G
# in rank 5. An exceptional S forces |A|<=4 and A disjoint from S:
# otherwise its only possible empty-trace witness is its own complement.
# In fact t counts exactly the shattered fours disjoint from A.
start = time.monotonic()
U, S = 511, 15
rank = [x.bit_count() for x in range(512)]
V = [x for x in range(512) if rank[x]<=4]
five = [x for x in range(512) if rank[x]==5]
w = [Fraction(1),Fraction(8,9),Fraction(3,4),Fraction(4,7),Fraction(1,3)]
def subs(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x

# For any order, coordinate downshifts send G into the downshift of its
# allowed rank-5 domain, preserve cardinality, and use only shattered
# probes of G. The full rank-5 domain shifts to the ballot family for a
# suitable convention on the order; only its rank counts are needed.
low = [sum(1<<x for x in range(512) if not(x>>j&1)) for j in range(9)]
def shift(z):
    for j,L in enumerate(low):
        b=1<<j
        z=(z&L) | ((z>>b)&L) | (z & ((z&L)<<b))
    return z
def elements(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

full = shift(sum(1<<x for x in five))
assert Counter(rank[x] for x in elements(full))=={0:1,1:8,2:27,3:48,4:42}
def hole_prices(r):
    # Average the holes over all 9! shift orders exactly by aggregating
    # according to the positions occupied by A, then relabeling Y.
    sums=Counter()
    for I in combinations(range(9),r):
        a=sum(1<<j for j in I)
        d=shift(sum(1<<x for x in five if x&a!=a))
        assert not(d&~full) and d.bit_count()==126-comb(9-r,5-r)
        for y in elements(full^d):
            sums[rank[y],(y&a).bit_count()]+=1
    ans={}
    for k in range(5):
        for j in range(min(r,k)+1):
            if k-j>9-r: continue
            ans[k,j]=Fraction(sums[k,j],comb(9,r)*comb(r,j)*comb(9-r,k-j))
    assert sum(comb(r,j)*comb(9-r,k-j)*v for (k,j),v in ans.items())==comb(9-r,5-r)
    assert ans[4,0]==w[4]
    return ans

# Independent integer trace updates on 16-bit lanes. The monotone hole
# certificate is:  D9(B)-t/6 >= -1 + sum_{shattered Y} c(Y),
# where c(Y) is the ballot-hole probability, less 1/6 for a disjoint four.
# For any actual choice of witnesses, this already bounds ALL extensions.
pad=0
lane={}
event=[0]*512
for j,y in enumerate(V):
    lane[y]=1<<(16*j)
    ix={t:k for k,t in enumerate(subs(y))}
    pad|=(65536-(1<<len(ix)))<<(16*j)
    for x in range(512):
        event[x]|=1<<(16*j+ix[x&y])
def complete_lanes(h):
    for a in (8,4,2,1):
        h &= h>>a
    return h

def run(r,until):
    A=((1<<r)-1)<<4
    price=hole_prices(r)
    c={p:z-(Fraction(1,6) if p==(4,0) else 0) for p,z in price.items()}
    assert min(c.values())>=0
    den=lcm(*(z.denominator for z in c.values()))
    masks=Counter()
    for y in V:
        z=int(den*c[rank[y],(y&A).bit_count()])
        if z: masks[z]|=lane[y]
    def credit(h):
        z=complete_lanes(h)
        return sum(v*(z&m).bit_count() for v,m in masks.items())
    print("rank",r,"exact hole prices by (probe size, intersection size)",
          {k:str(z) for k,z in price.items() if z},flush=True)
    dom=[x for x in five if x&A!=A]
    opts={s:[x for x in dom if x&S==s] for s in range(1,16)}
    # Every trace class must supply at least one witness. Their intersection
    # of lane masks is present even before a particular witness is selected.
    must={}
    for s,xs in opts.items():
        z=event[xs[0]]
        for x in xs[1:]: z&=event[x]
        must[s]=z
    h0=pad|event[A]
    for z in must.values(): h0|=z
    print("rank",r,"unconditional forced hole credit",Fraction(credit(h0),den),
          "needed",1,flush=True)
    nodes=0
    weak=0
    example=None
    class Timeout(Exception): pass
    class Weak(Exception): pass
    def dfs(h,remaining,B):
        nonlocal nodes,weak,example
        nodes+=1
        if nodes%128==1 and time.monotonic()>until: raise Timeout
        if credit(h)>=den: return
        if not remaining:
            H=[y for y in V if len({x&y for x in B})==1<<rank[y]]
            hv=[sum(rank[y]==k for y in H) for k in range(5)]
            t=sum(rank[y]==4 and not(y&A) for y in H)
            assert all(y not in B and (U^y) not in B for y in H if rank[y]==4 and not(y&A))
            val=252*(sum(a*b for a,b in zip(w,hv))-len(B)-Fraction(t,6))
            hole=sum(c[rank[y],(y&A).bit_count()] for y in H)
            assert hole==Fraction(credit(h),den)
            weak+=1
            example=(sorted(B),hv,t,str(val),str(hole))
            raise Weak
        # Branch on a trace with the fewest options not already certified.
        # If every choice closes, there is nothing to enumerate below it.
        best=None
        for s in remaining:
            xs=[(h|event[x],x) for x in opts[s] if credit(h|event[x])<den]
            if not xs: return
            if best is None or len(xs)<len(best[1]): best=(s,xs)
        s,xs=best
        rr=tuple(z for z in remaining if z!=s)
        for hh,x in xs:
            dfs(hh,rr,B+(x,))
    status="CERTIFIED all sizes, all extensions"
    try:
        dfs(h0,tuple(opts),(A,))
    except Timeout:
        status="UNKNOWN: time limit"
    except Weak:
        status="hole certificate alone insufficient; not a violation"
    print("rank",r,"result",status,"nodes",nodes,
          "first weak witness [masks,h,t,actual scaled slack,hole credit]",example,flush=True)

for r in range(1,5):
    run(r,min(start+267,time.monotonic()+62))
```
