```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="tprop3_"))
src = r'''
import hashlib, itertools, pickle, time
from collections import Counter
from functools import lru_cache
from pathlib import Path

class Page:
    def __init__(self, fronts, dim):
        bins = [[0]*128 for _ in range(dim)]
        self.low = self.high = pos = 0
        for F in fronts:
            assert F
            self.low |= 1 << pos
            for y in F:
                bit = 1 << pos
                for j,v in enumerate(y.to_bytes(dim,"little")):
                    bins[j][v] |= bit
                pos += 1
            self.high |= 1 << pos
            pos += 1
        for b in bins:
            for v in range(126,-1,-1):
                b[v] |= b[v+1]
        self.tabs = bins
        self.dim = dim

    @lru_cache(maxsize=40000)
    def orthant(self, x):
        z = -1
        for b,v in zip(self.tabs,x.to_bytes(self.dim,"little")):
            z &= b[v]
            if not z:
                break
        return z

    def covers_some(self, F):
        z = 0
        for x in F:
            z |= self.orthant(x)
        return bool((z+self.low) & self.high)

def run(B, folder, deadline):
    name = ''.join(map(str,B))
    path = Path(folder)/('checkpoint'+name+'.pkl')
    cols = list(itertools.product(*(range(b+1) for b in B)))
    cols += [tuple(-v for v in c) for c in cols[1:]]
    ci = {c:j for j,c in enumerate(cols)}
    perms = [p for p in itertools.permutations(range(3)) if tuple(B[i] for i in p)==B]
    pc = [[ci[tuple(c[i] for i in p)] for c in cols] for p in perms]
    offsets = [0,16*B[0],16*(B[0]+B[1])]
    chunks = [(1<<(16*b))-1 for b in B]
    pairs = sum(B)
    dim = 2*pairs
    guard = int.from_bytes(bytes([128])*dim,'little')
    zero = int.from_bytes(bytes([64])*dim,'little')
    qguard = int.from_bytes(bytes([0,128])*pairs,'little')
    step = []
    for c in cols:
        recips = []
        for r in range(3):
            eligible = delta = j = 0
            for i,b in enumerate(B):
                for k in range(1,b+1):
                    v = int(c[i]>=k)-int(c[i]<=-k)
                    d = v*(1-3*(i==r))
                    e = (v>0 and i!=r) or (v<0 and i==r)
                    if e:
                        eligible |= 255 << (8*j+8)
                    delta += (d << (8*j)) + ((d-3*int(e)) << (8*j+8))
                    j += 2
            recips.append((eligible,delta))
        step.append(recips)

    def advance(F,c):
        out = set()
        for e,d in step[c]:
            for x in F:
                y = ((x & ~e) | ((x<<8) & e)) + d
                if ((zero+guard-y) & qguard)==qguard:
                    out.add(y)
        return tuple(sorted(out))

    def pareto(F):
        out = []
        for y in F:
            hi = y | guard
            if not any(((hi-x)&guard)==guard for x in out):
                out.append(y)
        return tuple(out)

    def permstate(x,p):
        return sum(((x>>offsets[i]) & chunks[i]) << offsets[j] for j,i in enumerate(p))

    if path.exists():
        words,fronts,gens,g,k,status = pickle.loads(path.read_bytes())
    else:
        words,fronts,gens,g,k,status = [()],[(zero,)],[0],0,0,'running'
    pages = []
    def add_pages():
        while (len(pages)+1)*48 <= len(fronts)-1:
            j = 1+48*len(pages)
            pages.append(Page(fronts[j:j+48],dim))
    add_pages()

    def covered(F):
        if any(((zero+guard-x)&guard)==guard for x in F):
            return True
        for page in pages:
            if page.covers_some(F):
                return True
        for j in range(1+48*len(pages),len(fronts)):
            if all(any((((y|guard)-x)&guard)==guard for x in F) for y in fronts[j]):
                return True
        return False

    def save():
        path.write_bytes(pickle.dumps((words,fronts,gens,g,k,status),protocol=5))

    while status=='running' and g<len(gens) and time.monotonic()<deadline:
        j = gens[g]
        w = words[j]+(k,)
        if len(w)>29:
            status = 'packing-depth-limit'
            break
        F = advance(fronts[j],k)
        if not F:
            status = 'empty'
            print('EMPTY',B,'word IDs',w,'columns',[cols[h] for h in w],flush=True)
            break
        if not covered(F):
            F = pareto(F)
            gens.append(len(words))
            orbit = set()
            for p,pmap in zip(perms,pc):
                wp = tuple(pmap[h] for h in w)
                if wp not in orbit:
                    orbit.add(wp)
                    words.append(wp)
                    fronts.append(tuple(sorted(permstate(x,p) for x in F)))
            add_pages()
        k += 1
        if k==len(cols):
            k = 0
            g += 1
    if g==len(gens):
        status = 'closed'
    save()
    h = hashlib.sha256()
    for w in words:
        h.update(bytes([len(w)])+bytes(w))
    print(name,status,'columns',len(cols),'generator transitions',g*len(cols)+k,
          'generators',len(gens),'references',len(words),
          'refs by depth',sorted(Counter(map(len,words)).items()),
          'total Pareto states',sum(map(len,fronts)),'max frontier',max(map(len,fronts)),
          'reference-word SHA256',h.hexdigest(),flush=True)
    Page.orthant.cache_clear()
    return status
'''
(work/"closure.py").write_text(src)
ns = {}
exec(src,ns)
import time
print("workspace",work,flush=True)
deadline = time.monotonic()+247
if ns["run"]((3,2,2),work,deadline) == "closed":
    ns["run"]((3,3,3),work,deadline)
```
