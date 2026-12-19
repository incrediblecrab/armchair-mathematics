```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial

# Independently enumerate closed words, including nonsimple walks. A cut
# template stores only which gaps equal 1; realizations use actual positions.
layouts = defaultdict(list)
for k in range(1, 5):
    for cuts in combinations(range(1, 12), k):
        g = tuple(min(2, b-a) for a,b in zip(cuts, cuts[1:]))
        layouts[g].append(cuts)

def closed(length):
    out = []
    for g, realizations in layouts.items():
        k = len(g)+1
        if 2*k > length:
            continue
        cuts = tuple(c-1 for c in realizations[0])
        for w in product(range(k), repeat=length):
            if any(w.count(c)<2 for c in range(k)):
                continue
            p = list(range(12))
            path = [bytes(p)]
            for c in w:
                j = cuts[c]
                p[j],p[j+1] = p[j+1],p[j]
                path.append(bytes(p))
            if path[0] == path[-1]:
                out.append((g,w,path))
    return out

subs = {l:closed(l) for l in (2,4,6,8)}

def one_cut(x,y):
    ix = [k for k in range(12) if x[k]!=y[k]]
    return len(ix)==2 and ix[1]==ix[0]+1 and x[ix[0]]==y[ix[1]]

def block_options(g,w):
    # Include the option of a singleton containing no scheduled cut.
    first = 0
    opts = [(1,0)]
    for end in range(1,len(g)+2):
        if end==len(g)+1 or g[end-1]==2:
            opts.append((end-first+1, sum(first<=c<end for c in w)))
            first=end
    return opts

for short in (2,4):
    schedules = set()
    for js in combinations(range(10),short):
        s = tuple(int(j not in js) for j in range(10))
        schedules.add(min(s[t:]+s[:t] for t in range(10)))
    counts = Counter()
    bounds = [0,0,0]   # largest one-block size, sum of sizes, moves in two blocks
    for s in schedules:
        stabilizer = [t for t in range(10) if s[t:]+s[:t]==s]
        for (g,w,a),(h,z,b) in product(subs[short], subs[10-short]):
            if 2 not in g and 2 not in h:
                continue
            iw,iz=iter(w),iter(z)
            word=bytes(next(iw) if i==0 else 8+next(iz) for i in s)
            if any(word[t:]+word[:t]<word for t in stabilizer):
                continue
            x=y=0
            states=[]
            for i in s:
                states.append((a[x],b[y]))
                x+=i==0
                y+=i==1
            if len(set(states))<10:
                category="nonsimple"
            else:
                category="simple, no menu shortcut"
                for j,i in enumerate(s):
                    d=1
                    while s[(j+d)%10]==i:
                        d+=1
                        if one_cut(states[j][i],states[(j+d)%10][i]):
                            category="simple, menu shortcut"
                            break
                    if category=="simple, menu shortcut":
                        break
            counts[category,g,h]+=1
            for (p,n),(q,m) in product(block_options(g,w),block_options(h,z)):
                bounds=[max(bounds[0],p,q),max(bounds[1],p+q),max(bounds[2],n+m)]
    shaped, assigned = Counter(), Counter()
    for (cat,g,h), multiplicity in counts.items():
        shaped[cat]+=multiplicity
        # Expand all actual cut-position layouts, not a binomial estimate.
        for shortcuts,longcuts in product(layouts[g],layouts[h]):
            assigned[cat,1]+=multiplicity
            assigned[cat,2]+=multiplicity
    print("split",short,10-short,"max block bounds",bounds)
    assert bounds[0]<=4 and bounds[1]<=6 and bounds[2]<=8
    for cat in sorted(shaped):
        n=assigned[cat,1]
        assert n==assigned[cat,2]
        print(cat, "rotation classes",shaped[cat],"embedded words per assignment",n,
              "both assignments times 12! normalized entry reports",2*n*factorial(12))
```

