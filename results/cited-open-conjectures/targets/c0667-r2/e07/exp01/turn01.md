```python
from itertools import combinations
from math import comb

def path_from(parent, root, length):
    for _ in range(length):
        parent.append(root)
        root = len(parent) - 1
    return root

def quipu(word):
    b = (len(word) - 1) // 2
    parent = [-1]
    root = 0
    for a in word[:2]:
        path_from(parent, root, a)
    for j in range(1, b):
        root = path_from(parent, root, word[2*j])
        arms = word[-2:] if j == b-1 else (word[2*j+1],)
        for a in arms:
            path_from(parent, root, a)
    assert len(parent) == 1 + sum(word)
    return parent

def comet(n, k):
    parent = [-1]
    tip = path_from(parent, 0, n-2*k-1)
    return parent + [0]*k + [tip]*k

def above(parent, p, D):
    # Determinants of pI-D*A for each rooted subtree and its root deletion.
    det, minor = [p]*len(parent), [1]*len(parent)
    count = 0
    for i in range(len(parent)-1, -1, -1):
        a, c = det[i], minor[i]
        count += (a < 0) != (c < 0)
        if i:
            j = parent[i]
            det[j] = det[j]*a - D*D*minor[j]*c
            minor[j] *= a
    return count

def bracket(parent, rank, D):
    lo, hi = -1, 8*D
    while hi-lo > 1:
        m = (lo+hi)//2
        if above(parent, 2*m+1, D) >= rank:
            lo = m
        else:
            hi = m
    return 2*lo+1, 2*hi+1

def cert(parent, D):
    a, b = bracket(parent, 1, D)
    c, d = bracket(parent, 2, D)
    return (a-d, b-c), (a,b), (c,d)

def compositions(s, b):
    for cuts in combinations(range(1,s), b-1):
        yield tuple(y-x for x,y in zip((0,)+cuts, cuts+(s,)))

for n in (25,26):
    # Obtain an exact sector incumbent before screening the asymmetric trees.
    objects = []
    sizes = []
    for b in range(2,(n-2)//2+1):
        count = 0
        for s in range(b,(n-2)//2+1):
            for half in compositions(s,b):
                if half[0] > half[1]:
                    continue
                word = half + (n-1-2*s,) + half[::-1]
                objects.append((("word",word),quipu(word)))
                count += 1
        sizes.append(count)
    objects.append((("path",n),comet(n,0)))
    for a in range(1,n):
        for b in range(a,n):
            c = n-1-a-b
            if c < b:
                break
            parent = [-1]
            for length in (a,b,c):
                path_from(parent,0,length)
            objects.append((("Y",a,b,c),parent))

    coarse = sorted((cert(p,1<<18)[0],i) for i,(_,p) in enumerate(objects))
    print("n",n,"palindromic word counts by b>=2",sizes,
          "including paths and all single junctions",len(objects))
    F = 1<<48
    for _,i in coarse[:3]:
        label,parent = objects[i]
        print("incumbent",label,"F*(gap,lambda1,lambda2) brackets",cert(parent,F))
    print("coarse lower bound on omitted gaps:",coarse[3][0][0],"/",1<<18)
    cs = sorted((cert(comet(n,k),F),k) for k in range((n-2)//2+1))
    print("best two comets (F-scaled brackets, k):",cs[:2])
```
