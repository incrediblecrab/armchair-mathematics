```python
import itertools
import math
import random
import time
from collections import Counter
import numpy as np

start = time.monotonic()
rng = random.Random(470032)
names = "L0 L1 L2 L3 R0 R1 R2 R3 X1 X2 X3".split()
w = [9,9,9,1,9,9,9,1,9,9,1]
blue = np.zeros((11,11), dtype=bool)
edges = ([(i,4+j) for i in range(4) for j in range(4) if i != j or i == 0]
         + [(7+i,j) for i in (1,2,3) for j in (i,4+i)] + [(8,9),(9,10)])
for i,j in edges:
    blue[i,j] = blue[j,i] = True
red = ~blue

def measure(pool):
    x = np.asarray(pool, dtype=np.uint8)
    lo = np.ones(x.shape,dtype=np.uint8)
    hi = lo.copy()
    for d in range(1,x.shape[1]):
        q = red[x[:,:-d],x[:,d:]]
        a = (hi[:,d:] + 1)*q
        b = (lo[:,:-d] + 1)*q
        np.maximum(lo[:,:-d],a,out=lo[:,:-d])
        np.maximum(hi[:,d:],b,out=hi[:,d:])
    a,b = lo.max(1),hi.max(1)
    # Favor fewer offending endpoints when the global maximum is tied.
    cap = np.maximum(30,np.maximum(a,b).astype(int)-4)[:,None]
    penalty = np.maximum(0,lo-cap).sum(1) + np.maximum(0,hi-cap).sum(1)
    return list(zip(a.tolist(), b.tolist(), penalty.tolist()))

def runs(x):
    return [(c,len(list(g))) for c,g in itertools.groupby(x)]

def show(x):
    return " ".join(f"{names[c]}:{n}" for c,n in runs(x))

def expand(z):
    return [c for c,n in z for _ in range(n)]

def key(r):
    a,b,p = r
    return max(a,b),a+b,p

def energy(r):
    a,b,p = r
    return max(a,b) + 0.17*(a+b) + 0.016*p

def mutate(x):
    z = runs(x)
    for _ in range(14):
        y = z.copy()
        q = rng.randrange(10)
        if q <= 4:
            i = rng.randrange(len(y))
            c,n = y[i]
            k = rng.randint(1,n) if q <= 2 else n
            if k == n:
                y.pop(i)
            else:
                y[i] = (c,n-k)
            j = rng.randrange(len(y)+1)
            if q == 0 and j < len(y) and y[j][1] > 1:
                h,v = y[j]
                u = rng.randrange(1,v)
                y[j:j+1] = [(h,u),(c,k),(h,v-u)]
            else:
                y.insert(j,(c,k))
        elif q <= 6:
            i,j = sorted(rng.sample(range(len(y)),2))
            if q == 5:
                y[i],y[j] = y[j],y[i]
            else:
                y[i:j+1] = reversed(y[i:j+1])
        elif q == 7:
            i,j = rng.sample(range(75),2)
            v = x.copy()
            v[i],v[j] = v[j],v[i]
            y = runs(v)
        elif q == 8:
            i,j,k = sorted(rng.sample(range(len(y)+1),3))
            y[i:k] = y[j:k] + y[i:j]
        else:
            i,j = rng.sample(range(len(y)),2)
            c,n = y[i]
            h,v = y[j]
            if n < 2 or v < 2 or h == c:
                continue
            k = rng.randrange(1,min(n,v))
            y[i] = (c,n-k)
            y[j] = (h,v-k)
            for u,seg in sorted([(i,(h,k)),(j,(c,k))],reverse=True):
                y.insert(u,seg)
        v = expand(y)
        if v != x and max(Counter(c for c,n in runs(v)).values()) <= 5:
            return v
    return x.copy()

# Exhaustively obtain diverse low-rank contiguous starting orders on the
# 8-class core, evaluating the core at its actual multiplicities.
big = [i for i in range(11) if w[i]==9]
small = [3,7,10]
seeds = []
it = iter(itertools.permutations(big))
while batch := list(itertools.islice(it,256)):
    vals = measure(np.repeat(np.asarray(batch,dtype=np.uint8),9,axis=1))
    seeds.extend(u for u,r in zip(batch,vals) if max(r[:2])==36)
assert len(seeds)==240

def new():
    u = list(rng.choice(seeds))
    for c in small:
        u.insert(rng.randrange(len(u)+1),c)
    return expand([(c,w[c]) for c in u])

population = 160
full = [new() for _ in range(6*population)]
full.append(expand([(10,1),(2,9),(6,9),(8,9),(5,9),(0,9),(4,9),(1,9),(3,1),(7,1),(9,9)]))
scores = [r for i in range(0,len(full),160) for r in measure(full[i:i+160])]
ix = sorted(range(len(full)),key=lambda i:key(scores[i]))[:population]
cur = [full[i] for i in ix]
rr = [scores[i] for i in ix]
personal = cur.copy()
pr = rr.copy()
archive = {}
def save(x,r):
    u = tuple(x)
    if u not in archive:
        archive[u] = key(r)
for x,r in zip(cur,rr):
    save(x,r)
tested = len(full)
step = 0
while time.monotonic()-start < 215 and step < 2600:
    yy = [mutate(x) for x in cur]
    ss = measure(yy)
    tested += population
    phase = step % 160
    for i,(y,s) in enumerate(zip(yy,ss)):
        if key(s) < key(pr[i]):
            pr[i],personal[i] = s,y
            save(y,s)
        temp = (0.25,0.65,1.3,2.1)[i%4] * (1-0.88*phase/159)
        delta = energy(s)-energy(rr[i])
        if delta <= 0 or rng.random() < math.exp(-delta/temp):
            rr[i],cur[i] = s,y
    step += 1
    if step%160 == 0:
        elite = sorted(archive,key=archive.get)[:48]
        archive = {u:archive[u] for u in elite}
        print("generation",step,"tested",tested,"best",archive[elite[0]],
              "personal best max-rank histogram",sorted(Counter(max(r[:2]) for r in pr).items()),flush=True)
        for i in range(population):
            if i%5 == 0:
                x = new()
            elif i%5 == 1:
                x = personal[i]
            else:
                x = list(rng.choice(elite))
                for _ in range(rng.randrange(5)):
                    x = mutate(x)
            cur[i] = x
        rr = measure(cur)
        personal,pr = cur.copy(),rr.copy()
        tested += population
    if min(max(r[:2]) for r in ss) <= 30:
        for x,r in zip(yy,ss):
            if max(r[:2]) <= 30:
                save(x,r)
        break

elite = sorted(archive,key=archive.get)
print("steps, full evaluations:",step,tested)
seen = set()
for u in elite:
    r = measure([u])[0]
    if r[:2] in seen:
        continue
    seen.add(r[:2])
    assert [u.count(i) for i in range(11)]==w
    print("rank",r[:2],"word",show(u))
    if len(seen)==4:
        break
```
