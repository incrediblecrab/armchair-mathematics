```python
from collections import Counter

# Encode g by 16*g((4,3,2,1)/16), the image of an interior alcove point.
# Its signed residues recover the signed permutation, and its quotients
# recover the translation. A mirror label (i,j,h,k) means X_i+h*X_j=k.
B = 16
J = (0, 1, 3, 4)
walls = ((0,1,1,1), (0,1,-1,0), (1,2,-1,0), (2,3,-1,0), (2,3,1,0))

def moves(z):
    a,b,c,d = z
    return ((B-b,B-a,c,d), (b,a,c,d), (a,c,b,d),
            (a,b,d,c), (a,b,-d,-c))

point = [(4,3,2,1)]
index = {point[0]: 0}
length, parent, first, left = [0], [-1], [-1], []
for g,z in enumerate(point):
    row = []
    for s,t in enumerate(moves(z)):
        v = index.get(t,-1)
        if v == -1 and length[g] < 16:
            v = index[t] = len(point)
            point.append(t)
            length.append(length[g]+1)
            parent.append(g)
            first.append(s)
        row.append(v)
    left.append(row)

def affine_row(v):
    r = (v+8) % B - 8
    assert 1 <= abs(r) <= 4
    return 5-abs(r), (1 if r>0 else -1), (v-r)//B

def pulled_wall(a,s):
    i,j,h,k = walls[s]
    I,A,b = affine_row(point[a][i])
    K,D,c = affine_row(point[a][j])
    E = h*D
    return (min(I,K), max(I,K), A*E, (A if I<K else E)*(k-b-h*c))

right = [left[0]]
down = [[]]
for g in range(1,len(point)):
    a,s = parent[g],first[g]                  # g=s*a, reduced
    assert -1 not in right[a]
    right.append([left[b][s] for b in right[a]])
    # Deleting the first letter gives a; all other deletions take place
    # inside a. The right label of such a deletion is unchanged by prefix s.
    edges = [(a,pulled_wall(a,s))] + [(left[b][s],r) for b,r in down[a]]
    assert len({b for b,r in edges}) == length[g]
    assert all(b >= 0 and length[b] < length[g] for b,r in edges)
    down.append(edges)

desc = [tuple(s for s,b in enumerate(row) if b>=0 and length[b]<length[g])
        for g,row in enumerate(right)]
maximal = [all(s in ds for s in J) for ds in desc]
tops = [g for g in range(len(point)) if maximal[g]]

def word(g):
    out = []
    while g:
        out.append(first[g])
        g = parent[g]
    return tuple(out)

def minlift(g):
    for s in reversed(J):
        g = right[g][s]
    return g

def interval(w):
    u = minlift(w)
    assert length[u]+4 == length[w] and not set(J).intersection(desc[u])
    expr = word(u)+J
    I = {0}
    for s in reversed(expr):
        I.update([left[g][s] for g in I])
    assert -1 not in I and w in I and len(I)%16 == 0
    return I,expr

def slice_degree(g,f,up):
    return sum(r[:3]==f for _,r in down[g]) + sum(r[:3]==f for _,r in up[g])

stats = [Counter() for _ in range(13)]
eligible_hist = Counter()
lost_delta = Counter()
best = None
best_rank = None
for w in tops:
    I,expr = interval(w)
    L = length[w]
    C = stats[L-4]
    C["tops"] += 1
    up = {g:[] for g in I}
    for g in I:
        for b,r in down[g]:
            up[b].append((g,r))
    deg = {g:length[g]+len(up[g]) for g in I}
    assert deg[w] == L and min(deg.values()) >= L
    assert all(deg[right[g][s]]==deg[g] for g in I for s in J)
    witness = {g:g for g in I if deg[g]>L}
    for g in sorted(I,reverse=True):
        if g in witness:
            for b,_ in down[g]:
                if length[b]+1 == length[g]:
                    witness.setdefault(b,witness[g])
    for x in sorted(I):
        if not maximal[x]:
            continue
        C["pairs"] += 1
        if deg[x] != L:
            continue
        C["zero"] += 1
        pos = [(y,r) for y,r in up[x] if deg[y]>L]
        eligible = [(y,r) for y,r in pos if maximal[y]]
        lost = [(y,r) for y,r in pos if not maximal[y]]
        assert not pos or x in witness
        if not eligible:
            C["zero_no_positive_eligible"] += 1
        if x not in witness:
            continue
        C["witness"] += 1
        eligible_hist[len(eligible)] += 1
        if not eligible:
            C["fail"] += 1
        if lost:
            C["base_lost"] += 1
            if not eligible:
                C["base_lost_no_eligible"] += 1
        plus = special = False
        for y,r in lost:
            f = r[:3]
            dx,dy = slice_degree(x,f,up),slice_degree(y,f,up)
            assert dy-dx in (0,1)
            lost_delta[dy-dx] += 1
            if dy==dx+1:
                plus = True
                special |= f==(1,3,1)
        if plus:
            C["base_parallel_plus"] += 1
            if not eligible:
                C["base_parallel_plus_no_eligible"] += 1
        if special:
            C["base_e1_plus_e3_signal"] += 1
        rank = (not eligible, plus, special, bool(lost), -len(eligible), -L, -x)
        if best_rank is None or rank>best_rank:
            best_rank,best = rank,(w,x,witness[x])

keys = ("tops","pairs","zero","witness","fail","base_lost","base_parallel_plus")
print("Columns: len(u)",*keys)
for n,C in enumerate(stats):
    print(n,*(C[k] for k in keys))
total = sum(stats,Counter())
print("TOTAL", {k:total[k] for k in keys+("zero_no_positive_eligible",
      "base_lost_no_eligible","base_parallel_plus_no_eligible","base_e1_plus_e3_signal")})
print("Positive eligible neighbor histogram for zero bases with witness:",sorted(eligible_hist.items()))
print("Rejected positive edges by parallel slice degree difference:",dict(sorted(lost_delta.items())))

def left_mirror(g,v):
    a,b = point[g],point[v]
    nz = [i for i in range(4) if a[i]!=b[i]]
    if len(nz)!=2:
        return None
    i,j = nz
    di,dj = b[i]-a[i],b[j]-a[j]
    if abs(di)!=abs(dj):
        return None
    h = 1 if di==dj else -1
    m = a[i]+b[i]+h*(a[j]+b[j])
    if m%(2*B):
        return None
    return i+1,j+1,h,m//(2*B)

def text(expr):
    return ''.join(map(str,expr)) or 'e'

def embedding(g,expr):
    ix = []
    for j,s in enumerate(expr,1):
        a = left[g][s]
        if a>=0 and length[a]<length[g]:
            ix.append(j)
            g = a
    assert g==0
    return ix

if best is not None:
    w,x,z = best
    I,expr = interval(w)
    # Independent degree certificate: scan the full interval for actual
    # bisector mirrors of regular alcove points, with no deletion or quotient.
    def neighbors(g):
        return {v:r for v in I if (r:=left_mirror(g,v)) is not None}
    nx = neighbors(x)
    above = sorted(y for y in nx if length[y]>length[x])
    assert len(nx)==length[w]
    assert set(above)=={y for y in I if any(b==x for b,_ in down[y])}
    print("Selected pair: u,w,x,z =",text(expr[:-4]),text(expr),text(word(x)),text(word(z)))
    print("Lengths w,x,z =",*(length[g] for g in (w,x,z)))
    print("Degrees x,z =",len(nx),len(neighbors(z)))
    print("Subword positions (1-based): x in z, z in w =",embedding(x,word(z)),embedding(z,expr))
    print("All actual upward neighbors: word, left mirror, right mirror, right descents, degree, parallel degrees at x,y")
    for y in above:
        ny = neighbors(y)
        r = next(r for b,r in down[y] if b==x)
        # Conjugation by the left reflection x->y preserves its parallel family.
        f = nx[y][:3]
        dx = sum(t[:3]==f for t in nx.values())
        dy = sum(t[:3]==f for t in ny.values())
        print(text(word(y)),nx[y],r,desc[y],len(ny),(dx,dy))
```
