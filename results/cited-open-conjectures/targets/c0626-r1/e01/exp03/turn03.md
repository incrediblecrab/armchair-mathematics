```python
from itertools import product, combinations
from collections import Counter

F = tuple(product(range(3), repeat=2))
b = (1, 0)
DIRECTIONS = ((1, 0), (0, 1), (1, 1), (1, 2))

def dot(u,t):
    return sum(a*c for a,c in zip(u,t)) % 3

# Write d_i = x_i+j_i-2. Its choices are {0,+/-2} when
# h_i=u_i.t+eps*w_i=0, and {0,+/-1} otherwise. In both cases
# j_i = 1-h_i-d_i mod 3. Put M=V^T U, A=I+M, s=sum(v_i),
# b=sum((1-w_i)*v_i). The required (sum d_i, sum d_i*v_i) is
# (1,s-A*t) unmarked or (0,b-A*t) marked.

# Rank A = 1, failed filter: b outside im(A). If some i with
# u_i nonzero on ker(A) has v_j-v_i outside im(A), choose t so
# b-A*t is +/- (v_j-v_i), then vary t on its three-point fiber.
# The two sites can take opposite equal-magnitude deviations once
# the vanishing statuses agree. At least one affine form varies.
forms = [(a,c) for a,c in F]
fits = [sum(((a*z+c)%3 == 0) == ((e*z+f)%3 == 0) for z in range(3))
        for a,c in forms for e,f in forms if a or e]
print("rank-one fiber: affine-form pairs, minimum agreements:",len(fits),min(fits))
# Otherwise every v_j lies in v_i+im(A), so s-v_i is in im(A)
# since r=1 mod 3. In the fiber A*t=s-v_i choose u_i.t nonzero;
# taking d_i=1 alone repairs. Such an i exists because U has rank 2.

# Rank A = 0: t is free, marked residual b is fixed and nonzero.
# Normalize b=(1,0). Any distinct v_i,v_j on the same horizontal
# line give a marked pair repair if either u_i or u_j is nonzero.
# Thus each horizontal line containing an active row (u_i!=0)
# has just one occupied v-value. V^T U=-I implies at least two
# linearly independent active v-values. Enumerate these geometries.
#
# For either eps, we can make each active v-group contain a
# nonvanishing h_i simultaneously: choose one active site per group.
# With three groups choose representatives not all parallel (rank U=2).
# The union of at most three affine lines, not three distinct parallel
# lines, cannot cover F_3^2. Check both this fact and the pair test.
aff = [(u,c) for u in F for c in range(3) if u!=(0,0)]
def dirid(u):
    return next(i for i,d in enumerate(DIRECTIONS)
                if (d[0]*u[1]-d[1]*u[0])%3==0)
triples = [sum(all((dot(u,t)+c)%3 for u,c in E) for t in F)
           for E in combinations(aff,3) if len({dirid(u) for u,c in E})>1]
print("three nonparallel-as-a-family affine lines: cases, min uncovered:",
      len(triples),min(triples))

# At a v-group of size n having k>0 nonvanishing sites, the attainable
# group deviations are every integer in [-(2n-k),2n-k], hence include
# [-n,n]. Otherwise they are the even integers in [-2n,2n].
# Reduce each active group's size to 1,2,3 according to its residue
# and each inactive group's size to 0,1,2. The actual intervals contain
# the bounds used below, and s and r mod 3 are unchanged.
def possible(groups, target):
    P = {(0,0,0)}
    for (x,y),n,on in groups:
        ds = range(-n,n+1) if on else range(-2*n,2*n+1,2)
        P = {(l+d,(a+d*x)%3,(c+d*y)%3) for l,a,c in P for d in ds}
    return target in P

stats=Counter()
hard=[]
for k in (2,3):
    for levels in combinations(range(3),k):
        for xs in product(range(3),repeat=k):
            act=tuple(zip(xs,levels))
            if not any((x*v-y*u)%3 for (x,y),(u,v) in combinations(act,2)):
                continue
            ina=tuple(v for v in F if v[1] not in levels)
            for ms in product(range(1,4),repeat=k):
                G0=list(zip(act,ms,[True]*k))
                for ns in product(range(3),repeat=len(ina)):
                    if (sum(ms)+sum(ns))%3!=1:
                        continue
                    others=[(v,n) for v,n in zip(ina,ns) if n]
                    groups=G0+[(v,n,False) for v,n in others]
                    s=tuple(sum(v[i]*n for v,n,on in groups)%3 for i in range(2))
                    stats[k,"geometries_with_counts"]+=1
                    if possible(groups,(1,*s)):
                        stats[k,"unmarked_repair"]+=1
                        continue
                    stats[k,"need_marker"]+=1
                    for on in product((False,True),repeat=len(others)):
                        gm=G0+[(v,n,z) for (v,n),z in zip(others,on)]
                        if possible(gm,(0,*b)):
                            stats[k,"marked_repair_patterns"]+=1
                        else:
                            stats[k,"undecided_patterns"]+=1
                            hard.append((tuple(act),ms,tuple(others),on,s))
print("all-rank coarse coverage by number of active v-groups:",dict(stats))
print("unresolved reduced patterns (first 25):",len(hard),hard[:25])
```
