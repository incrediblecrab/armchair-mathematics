```python
from collections import Counter
from functools import cache
from itertools import combinations

# Final constraint reduction. No rearrangement of the embedding and no
# assumption that a densest subgraph is 2-connected are needed.
def v(r,i): return 9*r+i%9
A=[0]*38
for i in range(9):
    u,w,m=v(0,i),v(0,i+1),v(1,i)
    for s in range(2):
        p,q=v(2+s,i),v(2+s,i+1)
        for f in ((u,m,p),(w,q,m),(36+s,p,q),(m,q,p)):
            for x,y in combinations(f,2):
                A[x]|=1<<y
                A[y]|=1<<x
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
@cache
def mis(m):
    if not m: return 0
    u=min(bits(m),key=lambda j:(A[j]&m).bit_count())
    return 1+max(mis(m&~(A[j]|1<<j)) for j in bits((A[u]&m)|1<<u))
amin=mis((1<<38)-1)
print("host alpha:",amin)

# In a 2-connected 9-angulation, a disk bounded by a simple h-cycle
# with exactly two inner faces consists of its boundary plus one open ear:
# adding each open ear increments the number of inner faces by one.
# Check every possible ear length, attachment and labeled boundary coloring.
K=[m for m in range(128) if m.bit_count()==3]
nb={x:[y for y in K if not x&y] for x in K}
power=[{x:{x} for x in K}]
for l in range(1,8):
    power.append({x:set().union(*(power[-1][y] for y in nb[x])) for x in K})
for h in (4,6):
    ears=[(j,k,l) for j,k in combinations(range(h),2) for l in range(1,10)
          if k-j+l==9 and h-(k-j)+l==9]
    hist=Counter()
    def walk(path):
        if len(path)==h:
            if path[0]&path[-1]: return
            assert all(path[k] in power[l][path[j]] for j,k,l in ears)
            hist[tuple((path[0]&path[h//2]).bit_count() for _ in [0])]+=1
            return
        for y in nb[path[-1]]: walk(path+[y])
    for x in K: walk([x])
    L={l for j,k,l in ears}
    assert len(L)==1
    l=L.pop()
    assert all(len(z)==35 for z in power[l].values())
    print("two-face disk: perimeter, ears, path length, universally allowed ordered "
          "endpoint pairs, labeled boundary colorings:",
          h,len(ears),l,sum(map(len,power[l].values())),sum(hist.values()))

# In a minimum fractional counterexample, project to all faces of length 9
# by the plane folding lemma. Folding two distance-two vertices of a face
# splits off a digon and shortens the face by two; removing parallel edges
# cannot increase the number of odd faces. Work in a 2-connected block.
#
# A connected density witness inside this angulation can have leaves
# stripped. Its facial walks then have no immediate reversal. Any such
# facial walk of length 4 or 6 is simple: otherwise there is a nontrivial
# closed segment of length <=3, impossible without a reversal or triangle.
#
# Let r be the number of 9-faces inside one density-witness face. The
# perimeter has parity r. A 2-face cluster with perimeter 4 or 6 extends
# any outside coloring by the ear just tested. A 4-face cluster with
# perimeter 4 extends by the 55 exact square-disk signatures from turn 18.
# These exclusions apply at every scale M: on a square, with opposite
# deficits x,y, take x, y, M-x-y copies of the three base patterns.
def minper(r):
    if r%2: return 9
    if r==2: return 8
    if r==4: return 6
    return 4
def partitions(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p
def excess(p): return sum(9-minper(r) for r in p)

# Connect seed components with bridges if necessary. Lemma 1 gives
# m_G>=9*(n_G-2*alpha(G)); odd-face excess gives 2m_G>=4f_total+5f_odd.
# Together with Euler these bound the number of odd faces BEFORE folding.
# After folding all faces are 9-faces and their number has not increased.
total=0
for a in range(16,amin-1,-1):
    cap=113-7*a
    options=[]
    for R in range(cap+1):
        n=38+2*R
        mlo=9*(n-2*(a+R))
        for f in range(2,73,2):
            if 2*mlo<=4*n-8-5*f: options.append((R,f))
    assert options
    maxf=max(f for R,f in options)
    byf={f:max(map(excess,partitions(f))) for f in range(2,maxf+1,2)}
    # 7m>9n iff SUM(9-perimeter)>18, by Euler in the density witness.
    left=[(R,f,p) for R,f in options for folded in range(2,f+1,2)
          for p in partitions(folded) if excess(p)>18]
    total+=len(left)
    print("alpha bound, R cap, odd-face cap, maximum reduced excess, "
          "required excess, surviving integer cases:",
          a,cap,maxf,max(byf.values()),19,len(left))
assert total==0
```
