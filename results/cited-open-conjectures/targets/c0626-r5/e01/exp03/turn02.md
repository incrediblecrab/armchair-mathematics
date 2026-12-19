```python
from collections import defaultdict

q, n = 4, 8
U = (1 << 32) - 1
tau = 1 << q
lanes = U // 255
even = lanes * 0x55
odd = U ^ even

def bits(R):
    while R:
        b = R & -R
        yield b.bit_length() - 1
        R ^= b

def shift(R, x, z):
    m = lanes * ((1 << (8-z))-1)
    R = ((R & m) << z) | ((R & ~m) >> (8-z))
    if x & 1:
        R = ((R & 0x00ff00ff) << 8) | ((R >> 8) & 0x00ff00ff)
    if x & 2:
        R = ((R & 0xffff) << 16) | (R >> 16)
    return R

# A smaller reachable set at equal or greater length dominates for all
# future transitions. Process potential dominators first.
def pareto(scores):
    index = [0]*32
    kept = {}
    allids = 0
    for R in sorted(scores, key=lambda R: (-scores[R], R.bit_count(), R)):
        compatible = allids
        forbidden = U ^ R
        while compatible and forbidden:
            b = forbidden & -forbidden
            compatible &= ~index[b.bit_length()-1]
            forbidden ^= b
        if compatible:
            continue
        i = 1 << len(kept)
        kept[R] = scores[R]
        allids |= i
        for j in bits(R):
            index[j] |= i
    return kept

types = [(x,z) for x in range(4) for z in range(1,8,2)]
level = {1:0}
blocks = {}
d = 0
while level:
    blocks.update(level)
    nxt = {}
    for R in level:
        for x,z in types:
            S = R | shift(R,x,z)
            if not (S & tau):
                nxt[S] = d+1
    print("local length",d,"undominated",len(level),flush=True)
    level = pareto(nxt)
    d += 1
blocks = pareto(blocks)
print("local effects across lengths",len(blocks),flush=True)

# Local block elements have masks (1,x) and odd weights. Thus weight
# parity recovers the eliminated low mask. code j denotes a frontier
# state (j//8,j%8), on coordinates i,i+1 before elimination.
moves = []
for B,l in blocks.items():
    images = tuple(shift(B & (odd if j//8 & 1 else even),j//16,j%8)
                   for j in range(32))
    bad = sum(1 << j for j,s in enumerate(images) if s & tau)
    moves.append((l,bad,images))
tails = sorted(((l,sum(1 << (8*(j//8)+(4-j%8)%8) for j in bits(B)))
                for B,l in blocks.items()), reverse=True)

# i unrestricted width-three columns followed by a two-coordinate tail.
# Frontier scores are stored relative to 2i, so an exact fixed point
# certifies the same bound at every larger h.
front = {1:0}
for i in range(30):
    best = -100
    for R,score in front.items():
        for l,bad in tails:
            if l+score <= best:
                break
            if not (R & bad):
                best = l+score
                break
    h = i+2
    print("h",h,"frontier size",len(front),"max avoiding",best+2*i,
          "required",2*(h+q)-1,flush=True)
    if best+2*i >= 2*(h+q)-1:
        print("FULL CORE EXISTS: reconstruct this frontier",flush=True)
        break
    nxt = {}
    for R,score in front.items():
        js = tuple(bits(R))
        for l,bad,images in moves:
            if R & bad:
                continue
            S = 0
            for j in js:
                S |= images[j]
            v = score+l-2
            if v > nxt.get(S,-10000):
                nxt[S] = v
    nxt = pareto(nxt)
    if front == nxt:
        print("exact normalized fixed point at i =",i,flush=True)
        break
    front = nxt
```
