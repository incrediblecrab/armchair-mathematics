```python
import itertools, time, hashlib
from collections import Counter, deque

# Prioritize the six homogeneous letters of the 127-letter alphabet.
# All three gaps remain independently variable by row. For this subalphabet
# each threshold has sum_i D_i = 0, so dominance on D is equality. All future
# letters are invariant under agent permutations, allowing orbit compression.
start = time.monotonic()
letters = (1, 2, 3, -1, -2, -3)
classes = list(itertools.product(range(3), repeat=3))
states, ids = {}, {}
for sig in classes:
    options = []
    for r in sig:
        options.append([(a,b,-a-b) for a in range(-6,4) for b in range(-6,4)
                        if -6 <= -a-b <= 3 and a%3 == b%3 == (-a-b)%3 == r])
    s = sorted({tuple(sorted(zip(*t))) for t in itertools.product(*options)})
    states[sig] = s
    ids[sig] = {x:j for j,x in enumerate(s)}

lut = {}
for sig in classes:
    for c in letters:
        v = tuple((c>=k)-(c<=-k) for k in (1,2,3))
        ns = tuple((a+b)%3 for a,b in zip(sig,v))
        dest = []
        for x in states[sig]:
            bits = 0
            for j in range(3):
                y = tuple(sorted(tuple(d+(1-3*(i==j))*z for d,z in zip(row,v))
                                 for i,row in enumerate(x)))
                if all(max(row)<=3 for row in y):
                    bits |= 1<<ids[ns][y]
            dest.append(bits)
        tabs = []
        for off in range(0,len(dest),8):
            t = [0]*256
            for b in range(1,256):
                t[b] = t[b&(b-1)] | (dest[off+(b&-b).bit_length()-1]
                                      if off+(b&-b).bit_length()-1<len(dest) else 0)
            tabs.append(t)
        lut[sig,c] = ns,tabs

def step(sig,x,c):
    ns,tabs = lut[sig,c]
    y = 0
    for t,b in zip(tabs,x.to_bytes((x.bit_length()+7)//8,"little")):
        y |= t[b]
    return ns,y

sig0 = (0,0,0)
root = 1<<ids[sig0][((0,0,0),)*3]
live = {s:{} for s in classes}
live[sig0][root] = b""
q = deque([(sig0,root,b"")])
edges = inserted = 0
status = "closed"
deep = -1
while q:
    s,x,w = q.popleft()
    if live[s].get(x)!=w:
        continue
    if len(w)>deep:
        deep=len(w)
        if deep<15 or deep%5==0:
            print("source depth",deep,"edges",edges,"minimal refs",
                  sum(map(len,live.values())),flush=True)
    for k,c in enumerate(letters):
        ns,y = step(s,x,c)
        edges+=1
        if not y:
            status="empty"
            bad=tuple(letters[i] for i in w+bytes([k]))
            print("EMPTY projected word, scalar tags replicated in every row:",bad,flush=True)
            break
        pool=live[ns]
        if any((z&y)==z for z in pool):
            continue
        for z in [z for z in pool if (z&y)==y]:
            del pool[z]
        u=w+bytes([k])
        pool[y]=u
        q.append((ns,y,u))
        inserted+=1
    if status=="empty":
        break
    if time.monotonic()-start>225:
        status="time limit"
        break

print("homogeneous 333",status,"edges",edges,"insertions",inserted,
      "live refs",sum(map(len,live.values())),"max source depth",deep,flush=True)
if status=="closed":
    assert any(z&root==z for z in live[sig0])
    h=hashlib.sha256()
    checked=0
    for s in classes:
        for x,w in sorted(live[s].items()):
            assert x
            for k,c in enumerate(letters):
                ns,y=step(s,x,c)
                z=min(z for z in live[ns] if z&y==z)
                for b in (bytes(s),x.to_bytes(32,"little"),bytes([k]),z.to_bytes(32,"little")):
                    h.update(b)
                checked+=1
    print("verified minimal-reference edges",checked,"sha256",h.hexdigest(),
          "retained depth distribution",sorted(Counter(len(w) for p in live.values() for w in p.values()).items()))
elif status=="empty":
    # Recheck with labeled states, tracking D and the actual eligible repairs.
    F={((0,)*9,(0,)*9)}
    widths=[1]
    for c in bad:
        N=set()
        for d,r in F:
            for j in range(3):
                nd=[]; nr=[]
                for i in range(3):
                    for k in (1,2,3):
                        h=3*i+k-1
                        v=(c>=k)-(c<=-k)
                        nd.append(d[h]+(1-3*(i==j))*v)
                        nr.append(max(r[h],-v if i==j else v))
                if all(a<=3*b for a,b in zip(nd,nr)):
                    N.add((tuple(nd),tuple(nr)))
        F=N
        widths.append(len(F))
    assert not F
    print("labeled (D,R) frontier widths:",widths)
```
