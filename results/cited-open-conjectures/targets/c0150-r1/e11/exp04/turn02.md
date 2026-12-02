```python
from functools import cache
from sympy import Symbol, expand

# Verify the determinant identity before substituting any gadget messages.
def moment(word):
    return Symbol("L_" + "".join(sorted(word)))

def K(u, v):
    return moment(u)*moment(v) - moment(u+v)

def edge_sieve(word):
    result = 0
    for mask in range(1 << (len(word)-1)):
        term, run = (-1)**mask.bit_count(), word[0]
        for j, letter in enumerate(word[1:]):
            if not (mask >> j) & 1:
                term *= moment(run)
                run = ""
            run += letter
        result += term*moment(run)
    return result

det = K("a","c")*K("b","ab") - K("a","ab")*K("b","c")
assert expand(edge_sieve("abacb") - edge_sieve("babca") - det) == 0
print("Four-edge inclusion-exclusion: determinant identity verified symbolically.")

# Compute a small, directly interpretable integer certificate for each modular tie.
def parse(s):
    stack = [[]]
    for ch in s:
        if ch == "(":
            stack.append([])
        else:
            assert ch == ")" and len(stack) > 1
            t = tuple(sorted(stack.pop()))
            stack[-1].append(t)
    assert len(stack) == len(stack[0]) == 1
    return stack[0][0]

def join(blocks):
    t = blocks[-1]
    for root in reversed(blocks[:-1]):
        t = tuple(sorted(root + (t,)))
    return t

triples = [
    ("((()())(())())", "("*7 + ")"*7, "(((((()())()))())(((()()))))"),
    ("(((())()())())", "("*7 + ")"*7, "(((((())))(()))(()())(()()))"),
    ("((((())()))())", "(((((())))()))", "((((((()))())(()))((())))())"),
]

P = 10000019
p = [0] + [pow(1-pow(3,j,P), -1, P) for j in range(1,43)]

@cache
def message(t):
    f = [0,1]
    for child in t:
        g, s = message(child)
        h = [0]*(len(f)+len(g)-1)
        for i, x in enumerate(f):
            h[i] += x*s
            for j in range(1,len(g)):
                h[i+j] -= x*g[j]
        f = [x % P for x in h]
    return f, sum(x*y for x,y in zip(f,p)) % P

W = 48
@cache
def counts(t):
    # At weights <= W, no coloring uses a color greater than W.
    kids = [counts(child) for child in t]
    rows = []
    for k in range(W+1):
        cap = W-k
        f = [1] + [0]*cap
        for total, child_rows in kids:
            allowed = [total[d] - child_rows[k][d] for d in range(cap+1)]
            f = [sum(x*allowed[d-j] for j,x in enumerate(f[:d+1]) if x)
                 for d in range(cap+1)]
        rows.append([0]*k + f)
    return list(map(sum, zip(*rows))), rows

for idx, triple in enumerate(triples, 1):
    assert [s.count("(") for s in triple] == [7,7,14]
    a,b,c = map(parse, triple)
    left, right = join([a,b,a,c,b]), join([b,a,b,c,a])
    sl, sr = message(left)[1], message(right)[1]
    assert sl == sr, (idx, sl, sr)
    x, y = counts(left)[0], counts(right)[0]
    w = next((i for i in range(W+1) if x[i] != y[i]), None)
    print("tie,common residue at 3,first unequal weight and counts (ABACB,BABCA):",
          idx, sl, (w,x[w],y[w]) if w is not None else f"equal through {W}")
```
