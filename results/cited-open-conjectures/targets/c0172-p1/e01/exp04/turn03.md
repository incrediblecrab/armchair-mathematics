```python
from itertools import product
from collections import deque
from functools import lru_cache
from time import monotonic

# Strong sufficient test for ALL selections of marked hub faces:
# leave the cap faces empty, color the hub 4, require the inner cycle
# to be proper on {1,2,3} and to use all three colors. Then any selected
# cap inserts can be added: their three neighbors already form a rainbow.
# Unlike the fully marked transfer, check each departing inner vertex.
bit = [1, 2, 4, 8]
def outer(m):
    return 15 if m.bit_count() >= 3 else m
def inner(m):
    m &= 7                 # the hub is always seen
    assert m
    return 7 if m.bit_count() >= 2 else m

states = [(x,o,u,v) for x in range(3) for o in range(4)
          for u in (1,2,4,7)
          if u == 7 or (u != bit[x] and (o == 3 or bit[o] == u))
          for v in range(1,16) if v & bit[x] and outer(v) == v]
idx = {s:i for i,s in enumerate(states)}
N = len(states)

# A second copy of the state space records having used inner color 2
# (zero-based). The initial directed H edge is normalized to 0 -> 1.
def make(d,b,first):
    out = []
    for seen in (False,True):
        for x,o,u,v in states:
            r = 0
            for y in range(3 if d=='H' else 4):
                if first and (x,y) != (0,1):
                    continue
                if d == 'H' and x == y:
                    continue
                if b and len({x,o,y}) < 3:
                    continue
                for z in (bit if b else [0]):
                    if d == 'H':
                        if inner(u | bit[y] | z) != 7:
                            continue
                        t = (y,o,inner(bit[x] | bit[o] | z),outer(v | bit[y] | z))
                    else:
                        if outer(v | bit[y] | z) != 15:
                            continue
                        t = (x,y,inner(u | bit[y] | z),outer(bit[o] | bit[x] | z))
                    flag = seen or (d=='H' and y==2)
                    r |= 1 << (idx[t] + N*flag)
            out.append(r)
    return out

T = {(d,b,f):make(d,b,f) for d in 'HV' for b in (0,1)
     for f in ((False,True) if d=='H' else (False,))}
@lru_cache(maxsize=240000)
def advance(r,a):
    out, table = 0,T[a]
    while r:
        b = r & -r
        out |= table[b.bit_length()-1]
        r ^= b
    return out

starts = [i for i,s in enumerate(states) if s[0]==0]
I = tuple(1<<i for i in starts)
ends = tuple(v<<N for v in I)
width = (2*N+7)//8
def pack(rows):
    return int.from_bytes(b''.join(v.to_bytes(width,'little') for v in rows),'little')
def diagonal(rows):
    return sum(bool(a & b) for a,b in zip(rows,ends))

def search(label,q0,nxt,accept,limit):
    minimal, fifo = {},deque()
    def push(q,rows,w):
        k = pack(rows)
        bucket = minimal.setdefault(q,set())
        if any((v & k) == v for v in bucket):
            return
        bucket.difference_update([v for v in bucket if (v & k) == k])
        bucket.add(k)
        fifo.append((q,rows,k,w))
    push(q0,I,'')
    t = monotonic()
    expanded = checked = maxlen = 0
    low = None
    while fifo:
        q,rows,k,w = fifo.popleft()
        if k not in minimal[q]:
            continue
        if accept(q):
            checked += 1
            d = diagonal(rows)
            if low is None or d < low[0]:
                low = (d,w)
            if not d:
                print(label,"ZERO under extra cap-proper constraint:",w,flush=True)
                return
        expanded += 1
        maxlen = max(maxlen,len(w))
        if expanded % 64 == 0 and monotonic()-t > limit:
            print(label,"CUTOFF",expanded,"queue",len(fifo),"maxlen",maxlen,
                  "checked",checked,"min",low,flush=True)
            return
        for direction,qq in nxt(q):
            for mark in (0,1):
                a = (direction,mark,not w)
                push(qq,tuple(advance(r,a) for r in rows),
                     w+(direction if mark else direction.lower()))
    print(label,"EXHAUSTED; all positive","expanded",expanded,
          "retained",sum(map(len,minimal.values())),"maxlen",maxlen,
          "accepting checked",checked,"min among checked",low,flush=True)

print("base states",N,"seam rows",len(starts),flush=True)
def fans(L,S):
    def nxt(q):
        phase,k,j = q
        if phase=='S':
            if j<len(S):
                yield S[j],('S',k,j+1)
        else:
            yield L[j],(('L',min(k+1,2),0) if j+1==len(L) else ('L',k,j+1))
            if k==2 and j==0:
                yield S[0],('S',k,1)
    search(L+'^k '+S,('L',0,0),nxt,lambda q:q[0]=='S' and q[2]==len(S),38)
fans('HVVV','HVV')
fans('HHHV','HHV')

def nxt(q):
    h,v,r,last = q
    yield 'H',(min(3,h+1),v,min(2,r+(last!='H')),'H')
    if h:
        yield 'V',(h,min(3,v+1),r,'V')
search("all words, arbitrary annulus and cap marks",(0,0,0,''),
       nxt,lambda q:q==(3,3,2,'V'),190)
```
