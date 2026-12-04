```python
import itertools as it
import time
import numpy as np

def pentagonal_bipyramid(k):
    start = time.monotonic()
    M, g, B = 2*k+1, 2*k+3, k+1
    words = list(it.product(range(1, B+1), repeat=5))
    P = len(words)
    index = {w:i for i,w in enumerate(words)}
    places = [B**i for i in reversed(range(5))]
    def encode(d):
        return sum(a*b for a,b in zip(d,places))
    def bitset(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    def transpose(rows):
        nb = (P+7)//8
        buf = b"".join(x.to_bytes(nb,"little") for x in rows)
        a = np.frombuffer(buf,np.uint8).reshape(-1,nb)
        a = np.unpackbits(a,axis=1,bitorder="little")[:,:P]
        return [int.from_bytes(r.tobytes(),"little")
                for r in np.packbits(a.T,axis=1,bitorder="little")]
    # For endpoint distance d=k-|intersection|, allowable labels are d,d+1.
    box = []
    for ds in it.product(range(B),repeat=5):
        box.append(sum(1<<index[w] for w in it.product(
            *[tuple(p for p in (d,d+1) if 1<=p<=B) for d in ds])))
    masks = [z for z in range(1<<M) if z.bit_count()==k]
    dist = [[(z^t).bit_count()//2 for t in masks] for z in masks]
    R, S = [], []
    def visit(seq,groups):
        if len(seq)==5:
            R.append(box[encode(dist[seq[i]][seq[(i+1)%5]] for i in range(5))])
            a,b,c,d,e = [dist[j] for j in seq]
            sw = 0
            for i in range(len(masks)):
                sw |= box[((((a[i]*B+b[i])*B+c[i])*B+d[i])*B+e[i])]
            S.append(sw)
            return
        for j,z in enumerate(masks):
            # Palette permutations still available permute each group freely.
            for group in groups:
                take, leave = group&z, group&~z
                if leave and take >= (leave&-leave):
                    break
            else:
                visit(seq+(j,), tuple(t for group in groups
                                      for t in (group&z,group&~z) if t))
    visit((),((1<<M)-1,))
    rc, sc = transpose(R), transpose(S)
    print("k",k,"rim-coloring orbits",len(R),flush=True)

    # A new hub with spoke labels w creates no short odd cycle iff
    # every two-spoke path plus an opposite-parity old return costs >=g.
    W = np.array(words,dtype=np.int16)
    pairs = list(it.combinations(range(5),2))
    tables = []
    for i,j in pairs:
        reqE = 2*abs(W[:,i]-W[:,j])
        s = 2*(W[:,i]+W[:,j])
        reqO = g-np.minimum(s,2*g-s)
        E = [bitset(reqE<=a) for a in range(g+1)]
        O = [bitset(reqO<=a) for a in range(g+1)]
        tables.append([[e&o for o in O] for e in E])
    full = (1<<P)-1
    def allowed(E,O):
        ans = full
        for (i,j),tab in zip(pairs,tables):
            ans &= tab[E[i,j]][O[i,j]]
        return ans

    seen = set()
    eligible = bad = checked = 0
    examples = []
    lens = 2*W
    for rid,r in enumerate(words):
        if r in seen:
            continue
        orb = {v[h:]+v[:h] for v in (r,r[::-1]) for h in range(5)}
        seen.update(orb)
        D = np.full((10,10),g,dtype=np.int16)
        np.fill_diagonal(D,0)
        for i,p in enumerate(r):
            j = (i+1)%5
            for h in range(2):
                for f,l in ((0,2*p),(1,g-2*p)):
                    u,v = 2*i+h,2*j+(h^f)
                    D[u,v] = D[v,u] = l
        for t in range(10):
            D = np.minimum(D,D[:,t,None]+D[None,t,:])
        E,O = D[::2,::2],D[::2,1::2]
        if O.diagonal().min()<g:
            continue
        us = allowed(E,O)
        # Exact distances from each potential first hub to the five rim vertices.
        e = np.minimum((E[None,:,:]+lens[:,None,:]).min(axis=2),
                       (O[None,:,:]+g-lens[:,None,:]).min(axis=2))
        o = np.minimum((O[None,:,:]+lens[:,None,:]).min(axis=2),
                       (E[None,:,:]+g-lens[:,None,:]).min(axis=2))
        newE = np.minimum(E,np.minimum(e[:,:,None]+e[:,None,:],
                                       o[:,:,None]+o[:,None,:]))
        newO = np.minimum(O,np.minimum(e[:,:,None]+o[:,None,:],
                                       o[:,:,None]+e[:,None,:]))
        while us:
            t = us & -us
            u = t.bit_length()-1
            us ^= t
            vs = allowed(newE[u],newO[u]) & ((t<<1)-1)
            eligible += len(orb)*(2*vs.bit_count()-bool(vs&t))
            good_rim = rc[rid] & sc[u]
            while vs:
                z = vs & -vs
                v = z.bit_length()-1
                vs ^= z
                checked += 1
                if not (good_rim & sc[v]):
                    bad += len(orb)*(1 if v==u else 2)
                    if len(examples)<8:
                        examples.append((r,words[u],words[v]))
    print(dict(k=k,core="pentagonal bipyramid",all_labeled=B**15,
               eligible_labeled=eligible,integral_target_failures_labeled=bad,
               exact_joint_tests=checked,first_failures=examples,
               seconds=round(time.monotonic()-start,2)),flush=True)

for k in (2,3):
    pentagonal_bipyramid(k)
```
