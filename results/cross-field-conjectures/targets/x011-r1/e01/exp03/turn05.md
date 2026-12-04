```python
from itertools import product, combinations_with_replacement
from math import isqrt, comb
from collections import Counter

# Close the missing n=4 interval 511/512 <= q <= 1 on the ENTIRE decoder
# sphere. Write each effective vector as (alpha*(1-x_i), sqrt(d)*t_i),
# with alpha=sqrt(1-d), d=1-q, 0<=x_i<=1, |t_i|^2<=2*x_i-x_i^2.
# Independent sign flips fold each axis into this half-sphere.
H = 1 << 22
signs = [(1,)+s for s in product((-1,1), repeat=3)]
target = 12*H   # eight sign classes times beta_4 = 3/2, scaled by H
def up(a,b):
    return (a+b-1)//b
def rootup(z):
    r=isqrt(z)
    return r+int(r*r!=z)

# Analytic small-cap certificate, D=sum_i x_i <= 1/3:
# On the five nontie signs, choose the majority sign positive.
# Their longitudinal sum is alpha*(12-3D), and each is >= alpha*(2-D).
# Sum of transverse squares over ALL eight signs is <= 8*2D (unscaled).
# The three tie sign rows have Gram sum 4I-11^T. By Cauchy-Schwarz
# their three norms sum to <= sqrt(9*alpha^2*D^2+24*d*D)
# <= 3*alpha*D+4*d/alpha. Therefore the sum of all eight norms is
# <= 12*alpha + (4+8*D/(2-D))*d/alpha <= 12*alpha + 6*d <= 12.
ties=[s for s in signs if sum(s)==0]
major=[tuple(v if sum(s)>0 else -v for v in s) for s in signs if sum(s)]
assert [sum(s[i] for s in major) for i in range(4)]==[3]*4
assert all(sum(s[i]*s[j] for s in ties)==4*(i==j)-1
           for i in range(4) for j in range(4))
assert 28*512 <= 6*5*511   # alpha >= 511/512

def certify(box):
    lo,hi=zip(*box)
    if 3*sum(hi)<=H:
        return "small_cap"
    p=[H-u for u in lo]
    vals=[sum(s[i]*p[i] for i in range(4)) for s in signs]
    # Scalar Rademacher expectation is coordinatewise nondecreasing in
    # absolute coefficients, by conditioning on each individual sign.
    E=sum(abs(v) for v in vals)
    assert E<=target
    b=[rootup(h*(2*H-h)) for h in hi]
    B=sum(b)
    width=[h-l for l,h in box]
    mins=[]
    for s,v in zip(signs,vals):
        left=v-sum(w for w,e in zip(width,s) if e==1)
        right=v+sum(w for w,e in zip(width,s) if e==-1)
        mins.append(max(0,left,-right))

    # Triangle bound or sqrt(z^2+w)<=z+w/(2z), separately at each sign.
    # This first check ignores longitudinal contraction altogether.
    cost=sum(min(up(B,22),up(B*B,1022*m)) if m else up(B,22) for m in mins)
    if E+cost<=target:
        return "classical_slack"

    if min(mins)>0:
        # Keep the factor d in the error. c_s is a rounded-up rational
        # coefficient for 1/(2*alpha*|longitudinal sign sum|), in units
        # of H. Bound the weighted transverse squares by their Gram sum.
        scale=1<<34
        c=[up(256*scale,511*m) for m in mins]
        diag=sum(c)*sum(v*v for v in b)
        cross=sum(2*b[i]*b[j]*abs(sum(z*s[i]*s[j] for z,s in zip(c,signs)))
                  for i in range(4) for j in range(i))
        C=up(diag+cross,scale)
        # alpha <= 1-d/2. The resulting affine bound only needs checking
        # at d=0 and d=1/512. This retains exact classical endpoint ties.
        if 2*512*(target-E)>=2*C-E:
            return "slope_or_slack"
    return None

grid=sorted({0,H} | {H>>j for j in range(1,17)}
            | {j*H//32 for j in range(1,32)})
arcs=list(zip(grid,grid[1:]))
cnt=Counter()
miss=[]
maxdepth=0
def visit(box,dep=0):
    global maxdepth
    maxdepth=max(dep,maxdepth)
    key=certify(box)
    if key:
        cnt[key]+=1
        return
    if dep>=15:
        cnt["inconclusive"]+=1
        if len(miss)<5: miss.append(box)
        return
    i=max(range(4),key=lambda j:box[j][1]-box[j][0])
    l,r=box[i]; mid=(l+r)//2
    if mid==l:
        cnt["grid_limit"]+=1
        if len(miss)<5: miss.append(box)
        return
    cnt["split"]+=1
    for new in [(l,mid),(mid,r)]:
        visit(box[:i]+(new,)+box[i+1:],dep+1)

for ids in combinations_with_replacement(range(len(arcs)),4):
    visit(tuple(arcs[i] for i in ids))
print("n=4 full four-axis near-endpoint cover, q in [511/512,1],",
      "initial boxes",comb(len(arcs)+3,4),"counts",dict(cnt),
      "maxdepth",maxdepth,"unresolved examples (denominator %d)"%H,miss,flush=True)

# If complete, the weaker-ellipsoid result applies even to mixed Choi
# matrices and independently tilted receiver readouts. For orthogonal
# input axes a,b, the Choi observables sigma_a^T tensor sigma_u tensor I
# and sigma_b^T tensor I tensor sigma_v anticommute and square to I,
# hence |T1 a|^2 + |T2 b|^2 <= 1 by choosing u,v along the responses.
# Pick a along the largest singular value of the stronger marginal;
# choose b orthogonal to a in the weaker marginal's top-two input plane.
# Thus the weaker marginal's two largest squared singular values sum
# to <=1. Its ellipsoid is contained in the one tested in turns 4 and 5
# (q=max(1/2, largest squared singular value)).
```
