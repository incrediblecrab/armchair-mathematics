```python
from time import monotonic

class Lookup462:
    def __init__(self):
        # Dynkin labels of w^{-1} rho, for Cartan rows
        # (2,-1,0), (-2,2,-1), (0,-3,2).  rho has labels (1,1,1).
        self.labels = [(1, 1, 1)]
        self.index = {(1, 1, 1): 0}
        self.adj = [[-1]*3]
        self.parent = [(-1, -1)]
        self.length = [0]
        self.down = [()]
        self.cover = [()]
        self.shell = [(0, 1)]
        self.log = []
        self.offset = 0
        self.partial = [0]*7
        self.hit = None

    def extend(self):
        lo, hi = self.shell[-1]
        k = len(self.shell)
        for v in range(lo, hi):
            a, b, c = self.labels[v]
            images = ((-a, b+2*a, c), (a+b, -b, c+3*b), (a, b+c, -c))
            for s, m in enumerate(images):
                if self.labels[v][s] < 0:
                    assert self.adj[v][s] >= 0
                    continue
                assert self.labels[v][s] > 0
                u = self.index.get(m)
                if u is None:
                    u = len(self.labels)
                    self.index[m] = u
                    self.labels.append(m)
                    self.adj.append([-1]*3)
                    self.parent.append((v, s))
                    self.length.append(k)
                assert self.length[u] == k
                self.adj[v][s] = u
                self.adj[u][s] = v
        end = len(self.labels)
        for v in range(hi, end):
            p, s = self.parent[v]
            # Delete the last letter, or delete an earlier one and append s.
            # adj evaluates the product even when appending s shortens it.
            ds = (p,) + tuple(self.adj[u][s] for u in self.down[p])
            assert len(set(ds)) == k and all(0 <= u < hi for u in ds)
            self.down.append(ds)
            self.cover.append(tuple(u for u in ds if self.length[u] == k-1))
        self.shell.append((hi, end))

    def word(self, v):
        out = []
        while v:
            v, s = self.parent[v]
            out.append("abc"[s])
        return "".join(reversed(out)) or "e"

    def certificate(self, w, x):
        interval, todo = {w}, [w]
        while todo:
            for u in self.cover[todo.pop()]:
                if u not in interval:
                    interval.add(u)
                    todo.append(u)
        up = {u: [] for u in interval}
        for v in interval:
            for u in self.down[v]:
                up[u].append(v)
        degree = {u: self.length[u]+len(up[u]) for u in interval}
        L = self.length[w]
        assert degree[x] == L and all(degree[u] == L for u in up[x])
        y, z = next((y, z) for y in up[x] if self.length[y] == self.length[x]+1
                    for z in up[y] if degree[z] > L)
        return {"w": self.word(w), "length_w": L, "interval_size": len(interval),
                "x": (self.word(x), degree[x]), "y": (self.word(y), degree[y]),
                "z": (self.word(z), degree[z]),
                "all_up_at_x": [(self.word(u), degree[u])
                                for u in sorted(up[x], key=lambda v: (self.length[v], self.word(v)))]}

    def batch(self, k, first, end):
        # Each integer lane corresponds to one top. Counts cannot exceed the
        # number of elements in the ball; the high bit is reserved for tests.
        n = self.shell[k][1]
        width = max(n, k+1).bit_length()+1
        lanes = ((1 << (width*(end-first)))-1) // ((1 << width)-1)
        high = lanes << (width-1)
        bias = high-lanes
        target = [(k-j)*lanes for j in range(k+1)]
        I, count, detector, above, poscover, Dcover = ([0]*end for _ in range(6))
        for w in range(first, end):
            I[w] = 1 << (width*(w-first))
        pairs = zeros = belowpos = no_pos_cover = undetected = 0
        affected = 0
        for v in range(end-1, -1, -1):
            m = I[v]
            if not m:
                continue
            h = target[self.length[v]]
            # q = number of upward neighbors - corank, separately in each lane.
            assert (((high+count[v]-h) >> (width-1)) & m) == m
            zero = m & ~(((count[v] ^ h)+bias) >> (width-1))
            pos = m ^ zero
            D = zero & detector[v]
            U = zero ^ D
            hit = U & Dcover[v]
            if hit:
                w = first + ((hit & -hit).bit_length()-1)//width
                self.hit = self.certificate(w, v)
                return
            bp = zero & above[v]
            pairs += m.bit_count()
            zeros += zero.bit_count()
            belowpos += bp.bit_count()
            no_pos_cover += (bp & ~poscover[v]).bit_count()
            undetected += (bp & U).bit_count()
            affected |= bp
            assert not (D & ~bp)
            for u in self.down[v]:
                count[u] += m
                detector[u] |= pos
            closure = above[v] | pos
            for u in self.cover[v]:
                I[u] |= m
                above[u] |= closure
                poscover[u] |= pos
                Dcover[u] |= D
        assert undetected == 0, "cover test disagrees with independent positivity closure"
        return (end-first, pairs, zeros, belowpos, no_pos_cover, affected.bit_count(), undetected)

    def run(self, last, seconds=220, batchsize=384):
        start = monotonic()
        while len(self.log) <= last and self.hit is None:
            k = len(self.log)
            if k == len(self.shell):
                self.extend()
            lo, hi = self.shell[k]
            first = lo+self.offset
            end = min(first+batchsize, hi)
            row = self.batch(k, first, end)
            if self.hit is not None:
                print("HIT", self.hit, flush=True)
                return
            self.partial = [a+b for a, b in zip(self.partial, row)]
            self.offset += end-first
            if end == hi:
                self.log.append(tuple(self.partial))
                print("shell", k, *self.partial, flush=True)
                self.partial = [0]*7
                self.offset = 0
            if monotonic()-start >= seconds:
                break
        print("through", len(self.log)-1, "totals", tuple(map(sum, zip(*self.log))),
              "next_shell_tops_done", self.offset, "seconds", round(monotonic()-start, 2),
              flush=True)

print("columns: tops, interval pairs, zeros, zeros below positivity, of those without a positive cover, affected tops, undetected")
search = Lookup462()
search.run(24)
```
