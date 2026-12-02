```python
# Vertex order is (b,w); the only arrow is w -> b. There are no frozen vertices.
b, w = range(2)
vertices = (b, w)
gamma = [set() for _ in vertices]
delta = [set() for _ in vertices]
for source, target in [(w, b)]:
    direction = gamma if source == w else delta
    direction[source].add(target)
    direction[target].add(source)

def mutate(state, k):
    g = sum(state[i] for i in gamma[k])
    d = sum(state[i] for i in delta[k])
    new = list(state)
    new[k] = max(g, d) - state[k]  # (2.2), valid in either time direction
    return tuple(new), g - d

labels = (-1, 0)  # (b(1), w(0))
start, _ = mutate(labels, b)  # (b(-1), w(0)); not counted in the forward period
state = start
seen = set()
diffs = []
while state not in seen:
    seen.add(state)
    mid, db = mutate(state, b)
    after, dw = mutate(mid, w)
    diffs.extend((db, dw))
    print("state:", state, "Gamma-Delta:", (db, dw), "next:", after)
    state = after

assert state == start
h_gamma, h_delta = 2 + 1, 1 + 1  # h(A_r) = r+1
print("least tau period:", len(seen), "Theorem 1.1 tau period:", h_gamma + h_delta)
print("red:", sum(x > 0 for x in diffs), "blue:", sum(x < 0 for x in diffs),
      "ties:", diffs.count(0), "predicted red:", h_gamma * len(vertices))
```
