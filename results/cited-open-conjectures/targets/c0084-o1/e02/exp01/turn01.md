```python
from collections import Counter

# g = (i,j,a,b) acts by translation (i,j) after the signed permutation
# whose rows are a,b. Thus (i,j) identifies the right W_{1,2}-coset.
def left(s, g):
    i, j, a, b = g
    if s == 0:
        return (1-i, j, -a, b)
    if s == 1:
        return (j, i, b, a)
    return (i, -j, a, -b)

def test(n):
    e = (0, 0, 1, 2)
    word = (2,1) + (0,1,2,1)*(n-1) + (0,) + (1,2,1,2)
    ideal, w = {e}, e
    for s in reversed(word):
        ideal |= {left(s, g) for g in ideal}
        w = left(s, w)

    # Breadth-first lengths and one reduced expression per full-group element.
    elts, idx, length, parent = [e], {e: 0}, [0], [None]
    step = []
    for k, g in enumerate(elts):
        row = []
        for s in range(3):
            h = left(s, g)
            if h in ideal and h not in idx:
                idx[h] = len(elts)
                elts.append(h)
                length.append(length[k]+1)
                parent.append((s, k))
            row.append(idx.get(h, -1))
        step.append(row)
    L = length[idx[w]]
    assert len(elts) == len(ideal) and L == len(word) == 4*n+3

    diamond = {(i,j) for i in range(-n,n+1)
                     for j in range(-n+abs(i), n-abs(i)+1)}
    fibers = Counter(g[:2] for g in elts)
    assert set(fibers) == diamond - {(-n,0)} and set(fibers.values()) == {8}
    mx = {g[:2]: k for k,g in enumerate(elts)}  # last in breadth-first order
    x, mid, hidden = mx[(n-1,0)], mx[(0,n-1)], (1,n-1)
    assert mx[(0,-n)] == idx[w] and L-length[x] == 6

    # Delete each single letter of a reduced word, retaining even nonreduced
    # products. Strong exchange gives exactly the downward reflection images.
    down = []
    degree = length.copy()
    above = bytearray(len(elts))
    star, bridge = [], False
    for k,g in enumerate(elts):
        if k:
            s,h = parent[k]
            ds = [h] + [step[v][s] for v in down[h]]
        else:
            ds = []
        assert len(set(ds)) == length[k] and all(0 <= v < k for v in ds)
        down.append(ds)
        for v in ds:
            degree[v] += 1
        above[k] = k == x or any(above[v] for v in ds)
        if x in ds:
            star.append(k)
        if g[:2] == hidden and mid in ds:
            bridge = True

    q = [d-L for d in degree]
    for k,(i,j,_,_) in enumerate(elts):
        r = abs(i)+abs(j)
        through_o = i == -n or j == 0 or abs(i+n) == abs(j)
        predicted = 2*(n-r-((n-r)%2)) + 1 - int(through_o)
        assert q[k] == predicted
        assert not above[k] or r >= n-1

    actual = sorted((elts[k][:2], q[mx[elts[k][:2]]]) for k in star)
    expected = sorted([((0,n-1),1), ((0,1-n),1), ((n-1,1),1),
                       ((n-1,-1),1), ((1-n,0),0), ((n,0),0)])
    assert actual == expected and q[x] == 0
    assert bridge and above[mx[hidden]] and q[mx[hidden]] == 1
    assert hidden not in {p for p,_ in actual}
    upper = [k for k in range(len(elts)) if above[k]]
    upper_cosets = {elts[k][:2] for k in upper}
    assert max(q[k] for k in upper) == 1
    if n == 3:
        print("n=3: (upward image coset, defect at its maximum):", actual)
    if n in (3,4,5,8,16,24,32):
        print(f"n={n}: L={L}, full ideal={len(elts)}, "
              f"full [x,w]={len(upper)}, upper cosets={len(upper_cosets)}, "
              f"positive upper cosets={sum(q[mx[p]] == 1 for p in upper_cosets)}, "
              f"degrees(start,bridge,hidden)={(degree[x],degree[mid],degree[mx[hidden]])}")
    return len(elts)

total = sum(test(n) for n in range(3,33))
print("Verified n=3..32 inclusive;", total, "full-group top–element pairs.")
```
