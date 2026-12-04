```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
from fractions import Fraction
import numpy as np

def ors(bits):
    a = [0]
    for b in bits:
        a += [x | b for x in a]
    return a

def rot(x, j):
    return ((x << j) | (x >> (7-j))) & 127

# Exhaust every assignment of the seven measured shifts to Fano points.
base = [rot(11,j) for j in range(7)]
systems = set()
for p in permutations(range(7)):
    perm = ors([1 << j for j in p])
    systems.add(tuple(sorted(perm[s] for s in base)))
assert len(systems) == 30
pairs = {(f,l) for f in systems for l in range(128)}
aff = [ors([1 << ((a*j+b)%7) for j in range(7)])
       for a in range(1,7) for b in range(7)]
orbits = []
while pairs:
    f,l = min(pairs)
    # Horizontal multiplication is an automorphism; horizontal translation
    # of ALL shifts translates the resulting generators together. Reversing
    # column order and translating all lifts by one exchanges 0 and 1.
    orbit = {(tuple(sorted(p[s] for s in f)),p[l]^flip)
             for p in aff for flip in (0,127)}
    assert orbit <= pairs
    pairs.difference_update(orbit)
    orbits.append((f,l,len(orbit)))
print("label/lift orbits",len(orbits),"orbit size histogram",
      dict(sorted(Counter(x[2] for x in orbits).items())),flush=True)

pc = np.array([s.bit_count() for s in range(128)],dtype=np.uint8)
ru = np.array([ors([rot(x,j) for j in range(7)]) for x in range(128)],dtype=np.uint8)
words = defaultdict(list)
for k in range(3):
    for xs in combinations(range(1,127),k):
        for extra in ((),(0,),(127,),(0,127)):
            v = sorted(xs+extra)
            if v:
                words[len(v)].extend((v[0],)+tail for tail in permutations(v[1:]))
data = {}
for h,ws in words.items():
    w = np.array(ws,dtype=np.int16)
    e = 128*np.roll(w.astype(np.int32),1,axis=1)+w
    b = pc[w].sum(axis=1).astype(np.int64)
    pw = np.array([1<<j for j in range(7*h+1)],dtype=np.int64)
    data[h] = w,e,b,pw,pw[7*h-b]
del words

def sizes(c,e):
    u = c[e[:,0]].astype(np.int16)
    for j in range(1,e.shape[1]):
        u += c[e[:,j]]
    return u

def literal(w,f,l):
    h = len(w)
    blocks = [sum(rot(w[(j-((l>>i)&1))%h],i) << (7*j) for j in range(h))
              for i in range(7)]
    unions = ors(blocks)
    gens = [unions[s] for s in f]
    return sum((1 if i.bit_count()%2 else -1)*(1<<(7*h-v.bit_count()))
               for i,v in enumerate(ors(gens)) if i)

def go():
    stats = defaultdict(Counter)
    nearest = {}
    for f,l,mult in orbits:
        cyclic = tuple(sorted(rot(x,1) for x in f))==f
        coeff = Counter()
        for i,s in enumerate(ors(f)[1:],1):
            coeff[s] += 1 if i.bit_count()%2 else -1
        masks = np.array(list(f)+sorted(set(coeff)-set(f)))
        co = np.array([coeff[int(s)] for s in masks],dtype=np.int64)
        cost = pc[ru[:,masks&l][:,None,:] | ru[:,masks&(127^l)][None,:,:]].reshape(16384,-1)
        for h,(ws,es,bs,pw,benches) in data.items():
            n = h*7
            st = stats[cyclic,h]
            for i in range(0,len(ws),4096):
                w,e,b,bench = ws[i:i+4096],es[i:i+4096],bs[i:i+4096],benches[i:i+4096]
                ub = pw[n-sizes(cost[:,:7],e)].sum(axis=1)
                # Retain even potential half-benchmark scores to measure
                # close strict losses, not just potential wins.
                ix = np.flatnonzero(2*ub>=bench)
                st["tested"] += len(w)*mult
                if not len(ix):
                    continue
                z = pw[n-sizes(cost,e[ix])] @ co
                assert np.all(z>0)
                st["ties"] += int(np.sum(z==bench[ix]))*mult
                wins = np.flatnonzero(z>bench[ix])
                if len(wins):
                    j = wins[0]
                    t = ix[j]
                    word = [int(x) for x in w[t]]
                    assert literal(word,f,l)==int(z[j])
                    print("WIN columns, lift, Fano line masks, count, benchmark:",
                          word,l,f,int(z[j]),int(bench[t]),flush=True)
                    return
                below = np.flatnonzero((z<bench[ix])&(2*z>=bench[ix]))
                if len(below):
                    j = below[np.argmax(np.left_shift(z[below],b[ix[below]]))]
                    t = ix[j]
                    ratio = Fraction(int(z[j]),int(bench[t]))
                    key = (cyclic,h)
                    if key not in nearest or ratio>nearest[key][0]:
                        word = [int(x) for x in w[t]]
                        assert literal(word,f,l)==int(z[j])
                        nearest[key] = ratio,word,l,f,int(z[j]),int(bench[t])
    print("ALL LABELLED SIMPLE-CYCLE TESTS",sum(s["tested"] for s in stats.values()),
          "TIES",sum(s["ties"] for s in stats.values()),"WINS",0)
    for key in sorted(stats):
        st = stats[key]
        print("cyclic lines, length",key,"tests",st["tested"],"ties",st["ties"],
              "closest strict (ratio, columns, lift, lines, count, benchmark)",
              nearest.get(key,"all strict losses below 1/2"))
go()
```
