```python
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
import subprocess

wd = Path("p4link-ksw3qwo9").resolve()
src = (wd / "s.cpp").read_text()
old = "if(R==2)for(int i=4;i<=11;i++)h.push_back(i);"
assert src.count(old) == 1
(wd / "extended.cpp").write_text(src.replace(old, "for(int i=4;i<=13-R;i++)h.push_back(i);"))
subprocess.run(["c++", "-O3", "-std=c++17", str(wd/"extended.cpp"), "-o", str(wd/"extended")], check=True)
with (wd/"extended3").open("w") as f:
    subprocess.run([str(wd/"extended"), "3"], stdout=f, check=True, timeout=100)

def read(name):
    rows = {}
    for line in (wd/name).read_text().splitlines():
        p, q = line.split("|")
        r, _ = map(int, p.split(":")[0].split())
        P = tuple(map(int, p.split(":")[1].split()))
        fail, B, D = map(int, q.split()[:3])
        rows[r,P] = (fail,B,D)
    return rows

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def linkgraph(r,P,B,D):
    l = 13-r
    A = [0]*17
    def add(i,j):
        A[i] |= 1<<j
        A[j] |= 1<<i
    v = 0
    for h in P:
        for i in range(1,abs(h)):
            add(v,v+i)
        if h==-3:
            add(v+1,v+2)
        v += abs(h)
    assert v==l
    cb = 0
    for i,j in combinations(range(17),2):
        if l <= j < l+4:
            add(i,j)
        elif j>=l+4:
            if i>=l:
                if B>>cb & 1:
                    add(i,j)
                cb += 1
            elif D>>(r*i+j-l-4) & 1:
                add(i,j)
    return A

def copy(A):
    def go(C, later, common):
        if len(C)==4:
            for a in bits(common):
                for b in bits(A[a] & common):
                    for c in bits(A[b] & common & ~(1<<a)):
                        dmask = A[c] & common & ~(1<<a | 1<<b)
                        if dmask:
                            return C,(a,b,c,next(bits(dmask)))
            return
        while later.bit_count() >= 4-len(C):
            b = later & -later
            v = b.bit_length()-1
            later ^= b
            cn = common & A[v]
            if cn.bit_count() >= 4:
                w = go(C+(v,), later & A[v], cn)
                if w:
                    return w
    return go((),(1<<17)-1,(1<<17)-1)

def check(A,r):
    l = 13-r
    assert {v for v in range(17) if all(A[c]>>v&1 for c in range(l,l+4))}==set(range(l))
    assert max(a.bit_count() for a in A)<16 and not copy(A)
    e = sum(a.bit_count() for a in A)//2
    assert e<=65
    holes, repairs = [], []
    for u,v in combinations(range(17),2):
        if not (A[u]>>v & 1):
            A[u] ^= 1<<v
            A[v] ^= 1<<u
            w = copy(A)
            if w:
                c,p = w
                required = list(combinations(c,2))+[(i,j) for i in c for j in p]+list(zip(p,p[1:]))
                assert len(set(c+p))==8 and all(A[i]>>j&1 for i,j in required)
                assert any({i,j}=={u,v} for i,j in required)
                repairs.append((u,v))
            else:
                holes.append((u,v))
            A[u] ^= 1<<v
            A[v] ^= 1<<u
    return e, holes, repairs

def compact(P):
    return "".join("T" if h==-3 else (str(h) if h<10 else chr(ord("A")+h-10)) for h in P)

r2, small, ext = read("results2"),read("results3"),read("extended3")
assert set(small)<=set(ext) and all(ext[k][0]==small[k][0] for k in small)
checked = {}
for k,(fail,B,D) in {**r2,**ext}.items():
    r,P=k
    A=linkgraph(r,P,B,D)
    e,holes,repairs=check(A,r)
    assert len(holes)==fail, (r,P,B,D,e,fail,len(holes))
    checked[k]=(e,holes,repairs)
for name,rows in [("two exceptions",r2),("three, order <=3",small),("three, additional", {k:v for k,v in ext.items() if k not in small})]:
    groups=defaultdict(list)
    for k,(fail,B,D) in rows.items():
        groups[fail].append(compact(k[1]))
    print(name, "types",len(rows), "all optimum witnesses directly checked")
    for fail,Ps in sorted(groups.items()):
        print(f"{fail}:"," ".join(Ps))
    d=min(groups)
    for k,(fail,B,D) in rows.items():
        if fail!=d:
            continue
        r,P=k;l=13-r;e,holes,repairs=checked[k];A=linkgraph(r,P,B,D)
        zones=lambda i:"L" if i<l else ("C" if i<l+4 else "X")
        print("best example:",P,"edges",e,"repairs",len(repairs),
              "holes",sorted(Counter("".join(sorted((zones(i),zones(j)))) for i,j in holes).items()),
              "X-neighborhoods", [list(bits(A[x])) for x in range(l+4,17)])
        break
```
