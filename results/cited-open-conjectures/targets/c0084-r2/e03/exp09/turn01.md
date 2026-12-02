```python
from collections import Counter
from itertools import product

class Experiment:
    def __init__(self, p, r, envelope, xword, probe):
        # v_i = <alpha_i^vee, g^{-1} rho>, with all four pairings of rho equal to 1.
        # The orbit identifies g uniquely; v_j > 0 iff appending j increases length.
        self.p, self.r = p, r
        self.V = [(1, 1, 1, 1)]
        self.index = {self.V[0]: 0}
        self.parent, self.last, self.length = [-1], [-1], [0]
        self.steps = [[-1] for _ in range(4)]
        for j in map(int, envelope):
            for g in range(len(self.V)):
                if self.V[g][j] > 0:
                    self.step(g, j, create=True)

        # For a reduced expression g=bj, delete the last letter, or delete
        # any letter of b and then append j, even if the result is nonreduced.
        self.down = [()]
        for g in range(1, len(self.V)):
            b, j = self.parent[g], self.last[g]
            D = (b,) + tuple(self.step(h, j) for h in self.down[b])
            assert len(set(D)) == len(D) == self.length[g]
            assert all(self.length[h] < self.length[g] for h in D)
            self.down.append(D)

        self.x, self.probe = self.element(xword), self.element(probe)
        self.above = bytearray(len(self.V))
        self.above[self.x] = 1
        for g in sorted(range(len(self.V)), key=self.length.__getitem__):
            if any(self.above[h] for h in self.down[g]):
                self.above[g] = 1
        assert self.maximal(self.x) and self.above[self.probe]
        self.eligible = {g for g, D in enumerate(self.down)
                         if self.x in D and self.maximal(g)}

    def reflected(self, v, j):
        a, b, c, d = v
        if j == 0: return (-a, b+a, c, d+a)
        if j == 1: return (a+self.p*b, -b, c+self.r*b, d)
        if j == 2: return (a, b+c, -c, d+c)
        return (a+self.p*d, b, c+self.r*d, -d)

    def step(self, g, j, create=False):
        col = self.steps[j]
        h = col[g]
        if h < 0:
            v = self.reflected(self.V[g], j)
            h = self.index.get(v)
            if h is None:
                assert create and self.V[g][j] > 0
                h = len(self.V)
                self.index[v] = h
                self.V.append(v)
                self.parent.append(g)
                self.last.append(j)
                self.length.append(self.length[g]+1)
                for c in self.steps:
                    c.append(-1)
            col[g], col[h] = h, g
        return h

    def element(self, word):
        v = (1, 1, 1, 1)
        for j in map(int, word):
            v = self.reflected(v, j)
        return self.index[v]

    def word(self, g):
        s = []
        while g:
            s.append(str(self.last[g]))
            g = self.parent[g]
        return ''.join(reversed(s)) or 'e'

    def maximal(self, g):
        return self.V[g][1] < 0 and self.V[g][3] < 0

    def test(self, raw, w):
        L, x, u = self.length[w], self.x, self.probe
        assert self.maximal(w) and self.above[w]
        ideal, seen = [w], {w}
        degree = [0]*len(self.V)
        for g in ideal:
            degree[g] += len(self.down[g])
            for h in self.down[g]:
                degree[h] += 1
                if h not in seen:
                    seen.add(h)
                    ideal.append(h)
        assert degree[w] == L and all(degree[g] >= L for g in ideal)
        assert x in seen and u in seen
        eligible = self.eligible & seen
        positive = [g for g in ideal if self.above[g] and degree[g] > L]
        good = [g for g in eligible if degree[g] > L]
        case = ('positive_at_x' if degree[x] > L else
                'regular_above' if not positive else
                'detected_by_neighbor' if good else 'HIT')
        witness = (u if u in positive else
                   min(positive, key=lambda g: (self.length[g], self.word(g)))
                   if positive else None)
        def entry(g):
            return self.word(g), self.length[g], degree[g]
        detail = dict(raw=raw, L=L, ideal=len(ideal), x=entry(x), probe=entry(u),
                      positive_above=len(positive),
                      witness=entry(witness) if witness is not None else None,
                      eligible=sorted(map(entry, eligible)))
        return case, degree[x]-L, degree[u]-L, len(good), detail

def run(label, E, batches, reduced_only):
    all_tops = set()
    examples = set()
    for batch, words in batches:
        counts, defects, rescues = Counter(), Counter(), Counter()
        tops = set()
        for param, raw in words:
            counts['inputs'] += 1
            w = E.element(raw)
            if E.length[w] != len(raw):
                counts['nonreduced'] += 1
                if reduced_only:
                    continue
            tops.add(w)
            all_tops.add(w)
            case, qx, qu, ngood, detail = E.test(raw, w)
            counts[case] += 1
            defects[qx] += 1
            if qx == 0 and qu > 0:
                counts['zero_x_positive_probe'] += 1
            if case in ('detected_by_neighbor', 'HIT'):
                rescues[ngood] += 1
            control = label == 'duplicate' and param == ('1','1','1')
            if control:
                assert (detail['L'], detail['x'][2], detail['probe'][2]) == (8,8,9)
            if control or (case in ('detected_by_neighbor','HIT') and case not in examples):
                print('EXAMPLE', label, param, case, detail, flush=True)
                examples.add(case)
        print(label, batch, dict(counts), 'distinct_tested=', len(tops),
              'q_x_hist=', sorted(defects.items()),
              'number_of_defective_eligible_when_needed=', sorted(rescues.items()),
              flush=True)
    print(label, 'distinct_tested_overall=', len(all_tops), flush=True)

abc = list(product(('1','3','13'), repeat=3))
run('duplicate', Experiment(2, 3, '13013213013', '013', '0213'),
    [('all', [(t, t[0]+'0'+t[1]+'2'+t[2]+'013') for t in abc])], False)

for m, r in [(4,2), (6,3)]:
    batches = []
    for k in range(2,6):
        words = [(''.join(map(str, eps)),
                  ''.join('0123' if e else '013' for e in eps)+'1')
                 for eps in product((0,1), repeat=k)]
        batches.append((k, words))
    run('side_m'+str(m), Experiment(1, r, '0123'*5+'1', '13', '130'),
        batches, True)
```
