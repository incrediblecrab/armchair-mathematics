```python
from rect_local import *
for a,b in [(2,4),(2,5),(2,6),(3,4),(3,5)]:
    scan(a,b,49)
for a,b in [(2,3),(2,4),(2,5),(2,6),(3,3),(3,4),(3,5),(3,6),(4,5)]:
    ledger=json.load(open(f'rect_local_{a}_{b}.json'))
    passed=[(f,h) for f,h in profiles(a,b)
            if ledger.get((code(f)+b'/'+code(h)).decode(),[None,None])[1]=='pass']
    def univ(f):
        return max(dict(f.degree()).values())==len(f)-1
    no_center=[(f,h) for f,h in passed if not univ(f) and not univ(h)]
    print((a,b),'local passes with neither shore having a universal vertex:',len(no_center),
          'by intra-shore edge count:',sorted(Counter(len(f.edges)+len(h.edges)
                                                      for f,h in no_center).items()))
```

