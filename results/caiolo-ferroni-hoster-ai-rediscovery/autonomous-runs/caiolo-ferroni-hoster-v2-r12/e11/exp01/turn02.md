```python
from pathlib import Path
import tempfile
from time import monotonic

work = next(Path(".").glob("rectangle_chow_lci3i3xk"))
src = (work / "rect.py").read_text()
i = src.index("        orbit, children, child_sizes, links")
j = src.index("        covers.append(links)", i)
src2 = src[:i] + '''        targets, rows = {}, []
        for flat, residues in states:
            classes = {}
            for z, bit in zip(residues, bits):
                if z:
                    classes[z] = classes.get(z, 0) | bit
            row = []
            for z, extra in classes.items():
                target = flat | extra
                row.append(target)
                if target not in targets:
                    targets[target] = (residues,z)
            rows.append(row)
        children, child_sizes, links = [], [], []
        lookup = {}
        actual = 0
        while targets:
            target, (residues,z) = targets.popitem()
            idx = len(children)
            lookup[target] = idx
            seen = {target}
            stack = [target]
            while stack:
                cur = stack.pop()
                for shift, mask in gens:
                    sw = (cur ^ (cur >> shift)) & mask
                    nxt = cur ^ sw ^ (sw << shift)
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
            actual += len(seen)
            for other in seen.intersection(targets.keys()) if len(targets)<len(seen) else (p for p in seen if p in targets):
                lookup[other] = idx
                del targets[other]
            shift = 2*((z.bit_length()-1)//2)
            z2 = twice(z)
            mul = (0,z,z2,z^z2)
            rem = (tuple(norm(w ^ mul[(w>>shift)&3]) for w in residues)
                   if level+1 < stop else ())
            children.append((target,rem))
            child_sizes.append(target.bit_count())
        for row in rows:
            links.append(tuple(Counter(lookup[p] for p in row).items()))
        print("rank",level+1,"actual flats",actual,"orbits",len(children),
              "elapsed",round(monotonic()-tick,2),flush=True)
''' + src[j:]
src2 = src2.replace("        del orbit\n", "        del rows, lookup\n")
(work / "rect2.py").write_text(src2)
exec(compile(src2, str(work / "rect2.py"), "exec"))
for par in [(4,4,2,3),(4,4,3,3)]:
    print("case",par,flush=True)
    data = build(*par)
    for r in (7,8):
        solve(data,r)
```

