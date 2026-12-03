```python
import base64, hashlib, struct, zlib
from itertools import product
from collections import Counter

encoded = """c-rk(OOAsu49%z-v9!A2BrI5R3eLi^M^6L90UJ9hAWC4y6^fdV?L7P0V9d3}I{B6zlr8Hi|G#yQyTru`65E%1ejSZdZub5<U(SllQGB_2T;~4IF*xczs8t`S{k43N&R;1${H|y7B^Mr_$%`}Z`_Grp;&Qh-mb-xaN%-PCcnNqJOK|}UYxNQQxjuf*@3;8l_WU~FkLyRh%+9Clr}0DaXDf~=d{x{c`eHqX>)oP1$2x|7U>u}86mi1%7%Rq^<FhBuy=dpTpSR)5hWw88m&5qt>KE3sU3}qrlsR8wIFkOt;*!e$wR}<YVCpa?+Ft~I6CU$*->*VnH1_1aBERQw{4g$a{0LvbQawzsR%f*OvCwDzW2Q&s35$!ylQ04smAahE_W`CWzjx|AIp_f;E)jk5nDi6&>EHMLQaKUdZy{cnS|?IIzMxa=$od{$Dl=|)dO^Rc$MYu^_od$yx7M`OzosSU`&;x6a-}P%o?j<(z7$0f#i6U)VSfYlFqUOG%r|Bn>w2887%q7KaBn|qbwaHN`n(bCChV*82l+SW$2=~}@5-(t-#4~X*UA5|-Wq8g^BzF47y2RHhvUo1HooF{tv-y2r`IulzjgIyO&uHJVy9<K9ove}8~Oo#3j"""
raw = zlib.decompress(base64.b85decode(encoded))
assert hashlib.sha256(raw).hexdigest() == "c930190d077f430e0e14bb45eee3e3d66d2b47e8a151777d21db63b3f515134e"
reps = list(struct.iter_unpack("<51Q", raw))
def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
W = [w for w in product(range(4),repeat=5) if w == canon(w)]
actions = [tuple((k+d*j)%5 for j in range(5)) for k,d in product(range(5),(1,-1))]
def changed(d,perm):
    return sum(((d>>p)&1)<<i for i,p in enumerate(perm))
def bits(word):
    while word:
        b=word&-word
        yield b.bit_length()-1
        word-=b
front=set()
for perm in actions:
    dest=[W.index(canon(tuple(w[p] for p in perm))) for w in W]
    mp=[32*(z//32)+changed(z%32,perm) for z in range(64)]
    for row in reps:
        h=[0]*51
        for i,b in enumerate(row):
            h[dest[i]]=sum(1<<mp[z] for z in bits(b))
        front.add(tuple(h))
assert len(front)==107 and len(reps)==18
fincount = lambda row: sum(b>>31&1 for b in row)
print("invariant finished count histogram:", sorted(Counter(map(fincount,front)).items()))

# Represent each word by one default (absent or finished) and list only
# the genuinely partial words. Print those as maximal (bank, D) promises.
def maxima(b):
    ans=[]
    for z in bits(b):
        e,d=divmod(z,32)
        if not any(j!=z and j//32>=e and (j%32 & d)==d for j in bits(b)):
            ans.append((e,d))
    return tuple(ans)
partials=set()
for row in reps:
    for w,b in zip(W,row):
        if b and not b>>31&1: partials.add(maxima(b))
print("distinct nonempty nonfinished promise types",len(partials))
alphabet="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
if len(partials)<=len(alphabet):
    labels={m:alphabet[i] for i,m in enumerate(sorted(partials))}
    print("dictionary: label = maximal options in hex; 20 added for strong bank")
    print(" ".join(v+"="+",".join(f"{e*32+d:02x}" for e,d in k) for k,v in labels.items()))
    print("each row: finished-word bitset (hex); remaining nonempty word indices (decimal) and type")
    for row in reps:
        f=sum((b>>31&1)<<i for i,b in enumerate(row))
        for w,b in zip(W,row):
            if b>>31&1:
                rich=len(set(w))==3 and all(w[i-1]!=w[i] for i in range(5))
                assert b==(1<<(64 if rich else 32))-1
        print(f"{f:013x}", " ".join(f"{i}{labels[maxima(b)]}" for i,b in enumerate(row) if b and not b>>31&1))
else:
    print("using full 7344-byte binary certificate")
```
