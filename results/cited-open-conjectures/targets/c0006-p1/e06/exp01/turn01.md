```python
from itertools import combinations
from math import comb

# Alphabet indexed around the BLUE pentagon: equal or consecutive types
# are blue; distinct types at distance two are red.
blue = [[(i - j) % 5 in (0, 1, 4) for j in range(5)] for i in range(5)]

# A[i] is the longest alternating path starting at the left endpoint i
# in [i,j-1]. While inserting j, b is the reflected longest path
# starting at j in [i+1,j]. Both updates must use the OLD lengths.
def extend(word, A, x, compatible, limit, suffix_start=None):
    new = [1] * (len(word) + 1)
    b = 1
    for i in range(len(word) - 1, -1, -1):
        a = A[i]
        if compatible[x][word[i]]:
            new[i], b = max(a, b + 1), max(b, a + 1)
        else:
            new[i] = a
        if new[i] >= limit:
            return None
        if suffix_start is not None and i >= suffix_start and b >= 10:
            return None
    return new

# A projection onto three consecutive blue types has only one red
# type-pair: its two extremes. Build the prefix automaton of exactly
# the (5,5,5)-words avoiding the paper's AP11, merging identical states.
triple_blue = [[abs(i - j) < 2 for j in range(3)] for i in range(3)]
trans = [(0, 0, 0), (0, 0, 0)]  # 0 = dead, 1 = accepting leaf
intern = {}
projected = [0] * 16
rem = [5] * 3

def build(w, A):
    if len(w) == 15:
        projected[15] += 1
        return 1
    children = [0, 0, 0]
    for x in range(3):
        if not rem[x]:
            continue
        na = extend(w, A, x, triple_blue, 11)
        if na is None:
            continue
        rem[x] -= 1
        children[x] = build(w + (x,), na)
        rem[x] += 1
    key = tuple(children)
    if not any(key):
        return 0
    projected[len(w)] += 1
    if key not in intern:
        intern[key] = len(trans)
        trans.append(key)
    return intern[key]

root = build((), [])
print("q=0 projected words:", projected[15], "of", comb(15, 5)*comb(10, 5),
      "; viable prefixes by depth:", projected, flush=True)

def certificate(w):
    red = [[not blue[x][y] for y in w] for x in w]
    mask = sum(int(red[i][j]) << t
               for t, (i, j) in enumerate(combinations(range(25), 2)))
    triangles = sum(red[i][j] and red[i][k] and red[j][k]
                    for i, j, k in combinations(range(25), 3))
    ap = 0
    for a,b,c,d,e,f,g,h,i,j,k in combinations(range(25), 11):
        ap += not (red[a][k] or red[k][b] or red[b][j] or red[j][c]
                   or red[c][i] or red[i][d] or red[d][h] or red[h][e]
                   or red[e][g] or red[g][f])
    print("word:", w, "red mask:", f"0x{mask:075x}", "red edges:", mask.bit_count(),
          "triangles:", triangles, "of", comb(25, 3),
          "blue AP11:", ap, "of", comb(25, 11), flush=True)
    assert triangles == ap == 0

prefixes = [0] * 26
left = [5] * 5

def search(w, A, states, seen, first_red_end):
    prefixes[len(w)] += 1
    if len(w) == 25:
        certificate(w)
        return True
    for x in range(5):
        if not left[x]:
            continue
        # Quotient only by type relabellings, not by reversing vertex order.
        if (not seen and x != 0) or (seen == 1 and x in (3, 4)):
            continue
        used = seen | (1 << x)
        cut = first_red_end
        if cut is None and any(not blue[x][y] for y in w):
            cut = len(w) + 1
            # Any untouched consecutive pair is a suffix blue K10.
            if any(not (used & ((1 << y) | (1 << ((y+1) % 5))))
                   for y in range(5)):
                continue
        s = list(states)
        for center, symbol in ((x, 1), ((x-1) % 5, 2), ((x+1) % 5, 0)):
            s[center] = trans[s[center]][symbol]
            if not s[center]:
                break
        else:
            na = extend(w, A, x, blue, 11, cut)
            if na is not None:
                left[x] -= 1
                found = search(w + (x,), na, s, used, cut)
                left[x] += 1
                if found:
                    return True
    return False

found = search((), [], [root] * 5, 0, None)
print("balanced pentagon:", "certified witness" if found else "exhausted, no witness",
      "; symmetry-reduced viable prefixes by depth:", prefixes, flush=True)
```
