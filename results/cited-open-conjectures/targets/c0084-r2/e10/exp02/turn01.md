```python
from collections import Counter, defaultdict
from itertools import permutations, product
import numpy as np

# Store g by P=8*g(b), where 8*b=(3,2,1) is interior to the base alcove.
H = (3, 2, 1)
R = np.array([(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,1,0),
              (1,0,-1),(1,0,1),(0,1,-1),(0,1,1)], dtype=np.int64)
C = R.copy()
C[:3] *= 2
J = (0, 1, 3)
images = {0:(6,5,1), 1:(2,3,1), 3:(3,2,-1)}
lookup = {}
for perm in permutations(range(3)):
    for signs in product((1,-1), repeat=3):
        h = tuple(s*H[i] for s,i in zip(signs,perm))
        v = tuple(s*(i+1) for s,i in zip(signs,perm))
        shifts = {j:tuple(s*images[j][i]-h[a] for a,(s,i) in
                          enumerate(zip(signs,perm))) for j in J}
        lookup[tuple(t % 8 for t in h)] = (h,v,shifts)

def dots(p):
    a,b,c = p
    return (a,b,c,a-b,a+b,a-c,a+c,b-c,b+c)

def length(p):
    return sum(abs(z//8) for z in dots(p))

def desc_data(p):
    return lookup[tuple(t % 8 for t in p)]

def right(p,j):
    d = desc_data(p)[2][j]
    return tuple(a+b for a,b in zip(p,d))

def obj(p):
    h,v,_ = desc_data(p)
    return (tuple((a-b)//8 for a,b in zip(p,h)),v)

def chamber(p):
    return sum((t>0)<<i for i,t in enumerate(dots(p)))

def run(N,nu):
    w = tuple(8*N*t+h for t,h in zip(nu,H))
    coset = [w]
    for j in J:
        coset += [right(p,j) for p in coset]
    w = max(coset,key=length)
    L = length(w)
    assert len(set(coset)) == 8 and all(length(right(w,j)) == L-1 for j in J)
    levels = [set() for _ in range(9)]
    levels[0].add(w)
    up = [defaultdict(list) for _ in range(9)]
    jumps = Counter()
    for d in range(8):
        if d:
            assert levels[d] == up[d].keys()
        cur = sorted(levels[d])
        for start in range(0,len(cur),192):
            batch = cur[start:start+192]
            P = np.array(batch,dtype=np.int64)
            for a,c in zip(R,C):
                s = P @ a
                n = s//8
                # Precisely the integer hyperplanes separating b and g(b).
                ks = np.arange(min(0,int(n.min()))+1, max(0,int(n.max()))+1)
                i,j = np.nonzero(((ks>0)&(ks<=n[:,None])) |
                                 ((ks<=0)&(ks>n[:,None])))
                if not i.size:
                    continue
                Q = P[i] + (8*ks[j]-s[i])[:,None]*c
                dep = L - np.abs((Q @ R.T)//8).sum(axis=1)
                assert np.all(dep>d) and np.all((dep-d)%2==1)
                keep = dep<=8
                for ii,xyz,dd in zip(i[keep].tolist(),Q[keep].tolist(),dep[keep].tolist()):
                    x = tuple(xyz)
                    up[dd][x].append(batch[ii])
                    jumps[dd-d] += 1
                    if dd == d+1:
                        levels[dd].add(x)
    assert levels[8] == up[8].keys()

    # Minimize chamber-changing steps to ANY positive witness. Also compute
    # which single finite wall suffices for an entire path (a bit per wall).
    # Run both on saturated paths and on arbitrary upward reflection paths.
    INF, ALL = 99, (1<<9)-1
    state = {}
    eligible = flat = positive = onwall = fail = 0
    detectors, firstjump, moves, walls = Counter(), Counter(), Counter(), Counter()
    best = None
    for d,lev in enumerate(levels):
        for x in sorted(lev):
            U = up[d].get(x,())
            assert len(U) == len(set(U))
            q = len(U)-d
            assert q>=0 and length(x)==L-d
            e = all(length(right(x,j))==L-d-1 for j in J)
            ch = chamber(x)
            onwall += 0 in dots(obj(x)[0])
            eligible += e
            flat += e and q==0
            positive += q>0
            cm = am = 0 if q else INF
            co = ao = ALL if q else 0
            det = []
            if not q:
                for y in U:
                    dy,qy,ey,cy,mc,ma,oc,oa = state[y]
                    delta = ch ^ cy
                    mask = ALL if delta==0 else (delta if delta.bit_count()==1 else 0)
                    am = min(am,ma+bool(delta))
                    ao |= oa & mask
                    if dy==d-1:
                        cm = min(cm,mc+bool(delta))
                        co |= oc & mask
                    if ey and qy:
                        det.append(d-dy)
                assert (am<INF)==(cm<INF)
            state[x] = d,q,e,ch,cm,am,co,ao
            if e and not q and cm<INF:
                detectors[len(det)] += 1
                firstjump[min(det,default=0)] += 1
                moves[cm,am] += 1
                walls[not bool(co),not bool(ao)] += 1
                fail += not det
                key = (bool(det),len(det),-min(det,default=0),-cm,d,x)
                if best is None or key<best[0]:
                    best = (key,x)

    print("N,nu,w,L",N,nu,obj(w),L,
          "rank_sizes",[len(l) for l in levels],"edges_by_jump",dict(sorted(jumps.items())),
          flush=True)
    print("eligible,flat_eligible,positive_all,wall_translations",eligible,flat,positive,onwall,
          "critical",sum(detectors.values()),"failures",fail,
          "positive_eligible_neighbor_count_hist",dict(sorted(detectors.items())),
          "first_detecting_jump_hist",dict(sorted(firstjump.items())),
          "min_chamber_moves_(covers,all)",dict(moves),
          "requires_two_distinct_walls_(covers,all)",dict(walls),flush=True)
    if best is not None:
        x = best[1]
        path = [x]
        while state[path[-1]][1]==0:
            p = path[-1]
            d,_,_,ch,cm,*_ = state[p]
            path.append(min(y for y in up[d][p] if state[y][0]==d-1
                            and state[y][4]+(ch!=state[y][3])==cm))
        def item(p):
            d,q,*_ = state[p]
            return obj(p), L-d, L+q
        print("example (object=(lambda,signed_rows),length,degree):",
              "cover_path",[item(p) for p in path],
              "all_eligible_up",[item(p) for p in sorted(up[state[x][0]][x])
                                 if state[p][2]],flush=True)

for N in (4,8):
    for base in ((6,4,2),(4,-2,6),(-2,6,4)):
        for sign in (1,-1):
            run(N,tuple(sign*t for t in base))
```
