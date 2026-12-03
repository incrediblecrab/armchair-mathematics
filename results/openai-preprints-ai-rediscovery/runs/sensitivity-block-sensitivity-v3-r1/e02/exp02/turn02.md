```python
from collections import Counter, defaultdict

s = 5
paircap = (23, 21, 19, 17, 14, 10)
sizes = range(5)  # index j denotes size j+1

def profiles(j, room, support, prefix=()):
    if j == 6:
        yield prefix
        return
    top = min(room, support // j, 5 if j == 1 else room)
    for k in range(top+1):
        yield from profiles(j+1, room-k, support-j*k, prefix+(k,))

def change(c, j, delta, k=None):
    v = list(c)
    v[j] += delta
    if k is not None:
        v[k] += 1
    return tuple(v)

def mass(c):
    return sum((j+1)*c[j] for j in sizes)

# A sufficient test for survival: use only zero or one lost block per
# shift. H records that *some* coordinatewise shrinking gives an E profile.
# For 26 blocks every shift must lose one, by minimum initial support.
E, H = set(), set()
def one_loss_certificate(c, initial):
    if c[1] > paircap[c[0]]:
        return False
    if any(change(c,j,-1) not in E for j in sizes if c[j]):
        return False
    demands = []
    capacity = [(4-j)*c[j] for j in sizes]
    for r in range(1,5):
        if not c[r]:
            continue
        moved = change(c,r,-1,r-1)
        if not initial and moved in H:
            continue
        mask = 0
        for j in sizes:
            if capacity[j] and c[j] > int(j==r) and change(moved,j,-1) in H:
                mask |= 1 << j
        if not mask:
            return False
        demands.append(((r+1)*c[r],mask))
    # Integral bipartite matching: Hall on subsets of demand classes.
    subsets = [(0,0)]
    for count, mask in demands:
        new = [(n+count,m|mask) for n,m in subsets]
        if any(n > sum(capacity[j] for j in sizes if m>>j & 1)
               for n,m in new):
            return False
        subsets += new
    return True

initials, survivors = [], []
for c in sorted(profiles(1,26,67), key=mass):
    b = sum(c)
    N = mass(c)
    if b == 26:
        if c[1] <= paircap[c[0]] and 55 <= N and 2*N <= 130+c[0]:
            initials.append(c)
            if one_loss_certificate(c,True):
                survivors.append(c)
        continue
    if one_loss_certificate(c,False):
        E.add(c)
        H.add(c)
    elif any(change(c,j,-1,j-1) in H for j in range(1,5) if c[j]):
        H.add(c)

print("intermediate exact-size / shrink-closure certificate counts:",len(E),len(H))
print("N : initial profiles, profiles with a zero/one-loss certificate")
ct = Counter(map(mass,initials))
st = Counter(map(mass,survivors))
for n in sorted(ct):
    print(n,ct[n],st[n])
print("examples:",survivors[:4],survivors[-4:])
```
