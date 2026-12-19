```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np
import shutil
import time

start = time.monotonic()
red = [[(x-y) % 8 not in (1, 4, 7) for y in range(8)] for x in range(8)]
cliques = [s for s in combinations(range(8), 3)
           if all(red[x][y] for x, y in combinations(s, 2))]
diamonds = []
for s in combinations(range(8), 4):
    missing = [(x,y) for x,y in combinations(s,2) if not red[x][y]]
    if len(missing) == 1:
        a,b = missing[0]
        diamonds.append(tuple(1 if x == a else 2 if x == b else 0 if x in s else -1
                              for x in range(8)))

# On each diamond's 16 vertices, type 0 is universal and only 1--2 is blue.
# Enumerate all C(16,4)*C(12,4) projected words, not just block orders.
B = np.array(list(combinations(range(12),4)), dtype=int)
AA = list(combinations(range(16),4))
survivors = []
for u in range(0,len(AA),32):
    aa = np.array(AA[u:u+32],dtype=int)
    complement = np.array([[j for j in range(16) if j not in a] for a in AA[u:u+32]])
    W = np.zeros((len(aa),len(B),16),dtype=np.uint8)
    np.put_along_axis(W, np.broadcast_to(aa[:,None,:],(len(aa),len(B),4)), 1, axis=2)
    np.put_along_axis(W, complement[:,B], 2, axis=2)
    W = W.reshape(-1,16)
    L = np.ones_like(W)
    R = np.ones_like(W)
    ok = np.ones(len(W),dtype=bool)
    for d in range(1,16):
        edge = (W[:,:-d] + W[:,d:]) != 3
        a,b = L[:,1:],R[:,:-1]
        L,R = np.maximum(a,(b+1)*edge),np.maximum(b,(a+1)*edge)
        ok &= (L.max(axis=1)<=13) & (R.max(axis=1)<=13)
    survivors.append(W[ok])
S = np.concatenate(survivors)
print("compiler",shutil.which("c++"),"diamonds",len(diamonds),
      "diamond orders allowed",len(S),"of",len(AA)*len(B),flush=True)
if not len(S):
    print("UNSAT: already impossible on one induced diamond")
    raise SystemExit

def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
masks = [[bits(S[:,i]==t) for t in range(3)] for i in range(16)]
full = (1<<len(S))-1
membership = [[(k,d[x]) for k,d in enumerate(diamonds) if d[x]>=0] for x in range(8)]

# Independent verification: longest paths starting with either extreme,
# by explicitly choosing the next vertex (no skip-term recurrence).
def verify(w):
    n = len(w)
    @lru_cache(None)
    def high(i,j):
        return max([1]+[1+low(k,j-1) for k in range(i,j) if red[w[k]][w[j]]])
    @lru_cache(None)
    def low(i,j):
        return max([1]+[1+high(i+1,k) for k in range(i+1,j+1) if red[w[i]][w[k]]])
    hi = max(high(0,j) for j in range(n))
    lo = max(low(i,n-1) for i in range(n))
    tri = sum(not(red[w[i]][w[j]] or red[w[j]][w[k]] or red[w[i]][w[k]])
              for i,j,k in combinations(range(n),3))
    return lo,hi,tri

# Side state: word from its outer end, ranks anchored at each outer-side
# vertex going inward, and upper bounds on those ranks after including the gap.
def append_side(side,x):
    w,rs,caps = side
    z = 1
    rnew = list(rs)+( [1] )
    loss = 0
    for i in range(len(w)-1,-1,-1):
        if red[w[i]][x]:
            b = rs[i]
            loss += max(0,abs(z-b)-1)
            z,rnew[i] = max(z,b+1),max(b,z+1)
            if max(z,rnew[i])>13:
                return None
    loss += min(13,len(w)+1)-z
    return (w+(x,),tuple(rnew),caps),loss

def outside(side,other,x):
    # Reverse rank bounds through the new row of the known corner.
    # Each excess decrement here is paid for by a boundary deficit or a
    # red-edge excess in this corner, disjoint from both side budgets.
    row = 13
    cols = list(other[2])
    loss = 0
    for i,y in enumerate(other[0]):
        if red[x][y]:
            a = cols[i]
            loss += max(0,abs(a-row)-1)
            cols[i],row = min(a,row-1),min(row,a-1)
    return (side[0],side[1],side[2]+(row,)),(other[0],other[1],tuple(cols)),loss

clq_at = [[c for c in cliques if x in c] for x in range(8)]
def interface_ok(side,rem):
    count = list(rem)
    w,rs,caps = side
    for i in range(len(w)-1,-1,-1):
        x = w[i]
        count[x] += 1
        if rs[i]>caps[i] or any(sum(count[y] for y in c)>caps[i] for c in clq_at[x]):
            return False
    return True

nodes = Counter()
prunes = Counter()
deadline = start+245
class TimedOut(Exception): pass

def dfs(left,right,rem,dom,lp,rp,lossL,lossR,lossC):
    dep = len(left[0])+len(right[0])
    nodes[dep] += 1
    if sum(nodes.values())%2048==0 and time.monotonic()>deadline:
        raise TimedOut
    if dep==32:
        w = left[0]+right[0][::-1]
        cert = verify(w)
        if max(cert[:2])<=13:
            assert cert[2]==0 and all(w.count(x)==4 for x in range(8))
            print("WITNESS","".join(map(str,w)), "low/high/triangles",cert,flush=True)
            return True
        return False

    onleft = dep%2==0
    side,other = (left,right) if onleft else (right,left)
    for x in (range(1) if dep==0 else range(8)):
        if not rem[x]: continue
        nxt = append_side(side,x)
        if nxt is None:
            prunes["rank"]+=1
            continue
        s,q = nxt
        la,ra = lossL+(q if onleft else 0),lossR+(0 if onleft else q)
        # Reverse the complete word, then translate, if necessary so the
        # first half has the cheaper of the two disjoint side budgets.
        if la>2 or la+ra+lossC>4:
            prunes["side budget"]+=1
            continue
        s,o,h = outside(s,other,x)
        if la+ra+lossC+h>4:
            prunes["corner budget"]+=1
            continue
        nr = list(rem)
        nr[x]-=1
        if not interface_ok(s,nr) or not interface_ok(o,nr):
            prunes["gap interface"]+=1
            continue
        nd = list(dom)
        nptr = list(lp if onleft else rp)
        for k,t in membership[x]:
            p = nptr[k]
            nd[k] &= masks[p if onleft else 15-p][t]
            if not nd[k]: break
            nptr[k]+=1
        else:
            if dfs(s if onleft else o,o if onleft else s,nr,nd,
                   nptr if onleft else lp,rp if onleft else nptr,la,ra,lossC+h):
                return True
            continue
        prunes["diamond projection"]+=1
    return False

empty=((),(),())
try:
    found = dfs(empty,empty,[4]*8,[full]*len(diamonds),
                [0]*len(diamonds),[0]*len(diamonds),0,0,0)
    print("SAT" if found else "UNSAT: family excluded")
except TimedOut:
    print("INCOMPLETE: timed prefix of exhaustive search")
print("nodes by depth",sorted(nodes.items()),"prunes",dict(prunes),
      "seconds",round(time.monotonic()-start,2))
```
