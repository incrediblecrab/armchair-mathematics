```python
from itertools import combinations
from collections import Counter
import numpy as np

L = 16
ALL = (1 << L) - 1
S, T = 0x007f, 0x3f83
z = np.arange(ALL+1, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(ALL+1)], dtype=np.int16)
U = np.ones(ALL+1, dtype=bool)
for s in (S,T):
    U &= (pc[z&s] >= 2) & (pc[ALL^(z|s)] >= 2)
moves = []
for i,j in combinations(range(L),2):
    a = z[((z & (1<<i)) == 0) & ((z & (1<<j)) != 0)]
    moves.append((a,a^((1<<i)|(1<<j))))
while True:
    changed = False
    for a,b in moves:
        hit = U[a] & ~U[b]
        if hit.any():
            U[a[hit]], U[b[hit]] = False,True
            changed = True
    if not changed:
        break

def typ(x):
    return 2-(x&3).bit_count(), (x>>2)&4095, (x>>14).bit_count()

W = Counter(typ(int(x)) for x in z[U])
def representative(t):
    u,w,c = t
    return ((1<<(2-u))-1) | (w<<2) | (((1<<c)-1)<<14)

def rank(t):
    return 2-t[0]+t[1].bit_count()+t[2]

# Hall's matching formula on actual literal prefix counts. An excess of
# m forces m double uses of positions; adding m universal spare positions
# suffices by Hall since the original position neighborhoods are nested.
def hall(x,y):
    r,t = x.bit_count(),y.bit_count()
    m = max((x&((1<<k)-1)).bit_count()+(y&((1<<k)-1)).bit_count()-k
            for k in range(17))
    return m >= max(2,r+t-14)

V = [v for v in sorted(W) if hall(representative(v),representative(v))]
def packed(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")

def matrix(vs):
    if not vs:
        return []
    x = np.array([representative(v) for v in vs],dtype=np.int32)
    r = pc[x]
    cols = []
    for k in range(2,15):
        p = pc[x&((1<<k)-1)]
        # For a given first literal with prefix s and suffix t, the
        # second must satisfy both lower bounds at the SAME prefix.
        one = [packed(p >= k+2-s) for s in range(k+1)]
        zero = [packed(r-p <= 14-k-t) for t in range(17-k)]
        cols.append((p,r-p,one,zero))
    adj = [0]*len(vs)
    for p,t,one,zero in cols:
        for i,(a,b) in enumerate(zip(p.tolist(),t.tolist())):
            adj[i] |= one[a] & zero[b]
    return adj

R = matrix(V)
order = sorted(range(len(V)),key=lambda i:(-R[i].bit_count(),-W[V[i]],V[i]))
V = [V[i] for i in order]
R = matrix(V)
n = len(V)
full = (1<<n)-1
ids = {v:i for i,v in enumerate(V)}
literal = [representative(v) for v in V]
weights = [W[v] for v in V]
assert n == 12971 and sum(weights) == 21764

def bits(A):
    while A:
        bit = A & -A
        yield bit.bit_length()-1
        A ^= bit

def gate_rows(split):
    a = 2+2*split
    dic = {}
    for j,x in enumerate(literal):
        r = x.bit_count()
        t = max(2+split,r-(6-split))
        if (x&((1<<a)-1)).bit_count() < t:
            dic[r] = dic.get(r,0) | 1<<j
    ans = {}
    for r,A in dic.items():
        p = min(a,r,max(2+split,r-(6-split))-1)
        g = ((1<<p)-1) | (((1<<(r-p))-1)<<a)
        i = ids.get(typ(g),-1) if U[g] else -1
        ans[r] = (A,i)
    return ans
gates = [gate_rows(s) for s in range(7)]
def branches(A,s):
    ds = [(r,m&A,g) for r,(m,g) in gates[s].items() if m&A]
    ds.sort(key=lambda t:((A&R[t[2]]).bit_count() if t[2]>=0 else -1,t[0]))
    ch = []
    for r,m,g in ds:
        if g >= 0 and A&(1<<g):
            ch.append((r,A&R[g]))
        A &= ~m
    return ch

# Every printed cover is integer: each charge is paid to a clique of
# pairwise incompatible types, and the payments cover all type weights.
def greedy(A, bad, wt, decoder, audit=False):
    rem = wt.copy()
    cost = charges = 0
    while A:
        avail = A
        C = []
        while avail:
            i = (avail & -avail).bit_length()-1
            C.append(i)
            avail &= bad[i]
        if audit:
            assert all(not hall(literal[decoder[i]],literal[decoder[j]])
                       for i,j in combinations(C,2))
        d = min(rem[i] for i in C)
        cost += d
        charges += 1
        for i in C:
            rem[i] -= d
            if rem[i] == 0:
                A ^= 1<<i
    return cost,charges

bad = [full^r for r in R]
glob = range(n)
root = branches(full,3)
base = {r:greedy(A,bad,weights,glob)[0] for r,A in root}
print("root bounds:",base,flush=True)
rest = full
for m,g in gates[3].values():
    rest &= ~m
print("balanced no-outsider envelope weight:",sum(weights[j] for j in bits(rest)),flush=True)
target = 8546
def tighten(A):
    c,k = greedy(A,bad,weights,glob)
    if c <= target:
        return c,k,"global"
    js = list(bits(A))
    deg = {j:(R[j]&A).bit_count() for j in js}
    for mode,key in [
        ("local-degree",lambda j:(-deg[j],-weights[j],V[j])),
        ("local-reverse-ties",lambda j:(-deg[j],-weights[j],-j)),
        ("global-reverse-ties",lambda j:(-R[j].bit_count(),-weights[j],-j)),
        ("local-weighted",lambda j:(-deg[j]-3*weights[j],-deg[j],j))]:
        ix = sorted(js,key=key)
        B = (1<<len(ix))-1
        b = [B^row for row in matrix([V[j] for j in ix])]
        val,num = greedy(B,b,[weights[j] for j in ix],ix)
        if val <= target:
            val2,num2 = greedy(B,b,[weights[j] for j in ix],ix,audit=True)
            assert (val,num) == (val2,num2)
            return val,num,mode
    return c,k,"global"

# Isolate the unequal-rank case more finely: when the rank-7 outsider
# is present, decide explicitly whether there is also a rank-9 outsider.
# Do the same for the other balanced outsider ranks if needed.
pending = []
for r,A in root:
    if base[r] > target:
        pending.append((r,A,[t for t in (9,7,8,6,10,5,11,4,12,3,13,2,14) if t!=r],()))
closed,open_nodes = [],[]
while pending:
    r,A,todo,path = pending.pop()
    val,charges,mode = tighten(A)
    if val <= target:
        closed.append((r,path,val,charges,mode))
        continue
    for i,t in enumerate(todo):
        if t not in gates[3]:
            continue
        O,g = gates[3][t]
        if not (A&O) or g<0 or not (A&(1<<g)):
            continue
        if A&R[g] == A:
            continue
        more = todo[i+1:]
        pending.extend([(r,A & ~O,more,path+(-t,)),(r,A & R[g],more,path+(t,))])
        break
    else:
        open_nodes.append((r,A,path,val))
print("balanced rank branch certificates (+rank forces gate, -rank forbids outsiders):",
      closed,flush=True)
print("remaining rank patterns:",[(r,path,val) for r,A,path,val in open_nodes],flush=True)

# The no-outsider branch at an UNBALANCED split is automatically <=8492.
for r,A,path,val in open_nodes[:10]:
    options = []
    for s in (0,1,2,4,5,6):
        ch = branches(A,s)
        options.append((max((B.bit_count() for _,B in ch),default=0),s,ch))
    _,s,ch = min(options)
    print("extra split",r,path,s,[(t,tighten(B)) for t,B in ch],flush=True)
```
