```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic

# Last m=8 root. Normalize its three repeated pair labels to zero.
# Of the 26 distinct leftover parities, six disjoint d-pairs exist
# in some nonzero direction. Fourteen points remain, including two
# disjoint planes. Keep those planes as absorbers and reopen the six
# d-pairs; six more distinct original terms are still unused.
start = monotonic()
ALL = (1 << 64)-1
A = (0,0,0,1,2,4,8,16)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
LOW=[sum(1<<x for x in range(64) if not x&(1<<i)) for i in range(6)]
@lru_cache(maxsize=180000)
def tr(s,x):
    if s in (0,ALL): return s
    for i in bits(x):
        b=1<<i
        s=((s&LOW[i])<<b)|((s&(ALL^LOW[i]))>>b)
    return s
def append(D,x,w):
    return tuple(D[i] | (tr(D[i-w],x) if i>=w else 0) for i in range(len(D)))
DA=(1,)+(0,)*20
for a in A: DA=append(DA,a,1)

group=[]
for p in permutations((1,2,4,8,16)):
    g=[0]
    for v in p: g += [x^v for x in g]
    for v in range(32,64):
        group.append(tuple(g+[x^v for x in g]))
def base(C,D,G):
    if len(C)==5:
        yield C
        return
    allowed=ALL^(D[2]|D[10]|D[18])
    while allowed:
        b=allowed&-allowed
        c=b.bit_length()-1
        orb=set(g[c] for g in G)
        allowed &= ~sum(1<<x for x in orb)
        if not C or c>C[-1]:
            yield from base(C+(c,),append(D,c,2),[g for g in G if g[c]==c])
# The increasing point-stabilizer traversal can reach a set more than
# once. Take its actual orbit minimum before counting.
Cs={min(tuple(sorted(g[x] for x in C)) for g in group)
    for C in base((),DA,group)}
print("8-pair triple-frame root: five-quartet orbits",len(Cs),flush=True)

@lru_cache(None)
def layers(U):
    D=DA
    for x in U: D=append(D,x,2)
    return D
def standard(B):
    return min(tuple(sorted(x^v for x in B)) for v in set(B))
def configs(C):
    seen=set()
    GC=[g for g in group if tuple(sorted(g[x] for x in C))==C]
    for I in combinations(C,3):
        U=tuple(x for x in C if x not in I)
        for d in range(1,64):
            tag=(I,d)
            if tag in seen: continue
            seen.update((tuple(sorted(g[x] for x in I)),g[d]) for g in GC)
            def domain(i,j):
                D=layers(tuple(x for x in C if x not in (i,j)))
                e=tr(ALL^(D[2]|D[10]|D[18]),d)
                e &= tr(e,i^d)
                e &= tr(e,j^d)
                return e
            i,j,k=I
            e=domain(i,j)
            if not e: continue
            f=domain(i,k)
            g=domain(j,k)
            if not f or not g: continue
            group2=[p for p in GC if p[d]==d and set(p[x] for x in I)==set(I)]
            done=set()
            for y in bits(e):
                for z in bits(f&tr(g,y)):
                    B=standard((0,i^d,y,y^j^d,z,z^k^d))
                    if B in done: continue
                    done.update(standard(tuple(p[x] for x in B)) for p in group2)
                    yield B,U,d

cfg=set()
for C in sorted(Cs): cfg.update(configs(C))
print("split configurations before final cross-orbit deduplication",len(cfg),
      "elapsed",round(monotonic()-start,1),flush=True)
# Only 3840 root stabilizers, but avoid recomputing the action at every
# configuration by looking up transformed quartet/direction keys.
seen=set()
reps=[]
for B,U,d in sorted(cfg):
    if (B,U,d) in seen: continue
    reps.append((B,U,d))
    seen.update((standard(tuple(g[v] for v in B)),tuple(sorted(g[v] for v in U)),g[d])
                for g in group)
print("inequivalent full-block configurations",len(reps),flush=True)

# For j partially selected d-pairs and s extra singles, parity in the
# 5-dimensional quotient must vanish to test a lift. If it vanishes
# and j>0, orient the pairs so the initial sum has parity zero.
# Switching one endpoint adds d+2y_i for an unknown y_i. Therefore a
# full switch cube must fit the two sets of available high labels.
# Test the square and the two parity tetrahedra of a 3-cube. For j=0
# the unbroken parity may be either 0 or d.
@lru_cache(maxsize=20000)
def diff(S):
    x=0
    for v in bits(S): x |= tr(S,v)
    return x
@lru_cache(maxsize=20000)
def cube(E,O,d,j):
    if j==0: return bool(E or O)
    if not E or not O: return False
    if j==1: return True
    if not (diff(E)&tr(diff(O),d)): return False
    if j==2: return True
    # A cube with >=3 generators restricts to a 3-cube. Translate one
    # even vertex to e, choose its three adjacent odd vertices. Their
    # differences to e specify all remaining vertices, including the
    # odd triple-switch vertex. Repeated high labels are allowed.
    for e in bits(E):
        for a in bits(O):
            choices=O&tr(E,e^a^d)
            for b in bits(choices):
                # even bc, and odd abc, in addition to the tests for ac.
                if choices&tr(E,e^b^d)&tr(O,a^b^d): return True
    return False

def rules(B,U,d):
    D=layers(U)
    @lru_cache(None)
    def out(M):
        if not M: return (1,)
        b=M&-M
        S=out(M^b)
        x=B[b.bit_length()-1]
        return tuple(v|tr(w,x) for v,w in zip(S+(0,),(0,)+S))
    bad=[set() for _ in range(7)]
    for s in range(7):
        for I in range(64):
            j=I.bit_count()
            if (j+s)%2 or not (j+s): continue
            L=out(63^I)
            ok=[]
            for odd in (0,1):
                f=0
                for o in range(odd,len(L),2):
                    t=0
                    for target in (4,12,20):
                        k=target-(j+s)//2-o
                        if 0<=k<len(D): t|=D[k]
                    if t:
                        carry=d if (o+odd)%4==2 else 0
                        for v in bits(L[o]): f|=tr(t,v^carry)
                ok.append(ALL^f)
            if not cube(*ok,d,j): bad[s].add(I)
    return bad

# Normalize the affine frame of the six projected paired sites in F2^5.
# Labelled site order stays fixed. The remaining six projected singles
# may occur twice at a site, but never at one of the six paired sites.
def frames(coords=(0,),r=0):
    if len(coords)==6:
        yield coords
        return
    for v in range(min(32,(1<<r)+1)):
        if v not in coords:
            yield from frames(coords+(v,),r+(v==1<<r))
frames6=list(frames())
print("labelled affine frames of six distinct projected sites",len(frames6),flush=True)

def possible(bad):
    for P in frames6:
        sums=[0]
        for x in P: sums += [z^x for z in sums]
        ban=[{sums[I] for I in layer} for layer in bad]
        if 0 in ban[0]: continue
        cand=[v for v in range(32) if v not in P and v not in ban[1]]
        def extend(S,L,first):
            if len(S)==6: return S
            for ix in range(first,len(cand)):
                x=cand[ix]
                if len(S)>=2 and S[-2]==x: continue
                new=[L[0]]
                for k in range(1,len(L)+1):
                    t={y^x for y in L[k-1]}
                    if t&ban[k]: break
                    new.append(t|(L[k] if k<len(L) else set()))
                else:
                    ans=extend(S+(x,),new,ix)
                    if ans is not None: return ans
            return None
        S=extend((),[{0}],0)
        if S is not None: return P,S
    return None

rulecache={}
tested=passed=0
first=None
for B,U,d in reps:
    bad=rules(B,U,d)
    key=tuple(tuple(sorted(s)) for s in bad)
    if key not in rulecache: rulecache[key]=possible(bad)
    ans=rulecache[key]
    tested+=1
    if ans:
        passed+=1
        if first is None: first=(B,U,d,*ans,tuple(map(len,bad)))
    if monotonic()-start>261: break
print("checked / passed / total",tested,passed,len(reps),
      "different projected constraints",len(rulecache),
      "first (offset labels, outside labels, d, projected pair sites, projected singles, bans)",
      first,"seconds",round(monotonic()-start,1),flush=True)
```
