```python
from pathlib import Path
import subprocess, sys

work = Path("ht-poly-dhxgqj0k").resolve()
assert (work / "catalog").is_file() and (work / "exact.py").is_file(), "Previous catalog unavailable"
script = r'''
import sqlite3, sys, time
from pathlib import Path
from fractions import Fraction
from exact import parse, exact_lp, verify_positive

def replace(rot, adj, mark):
    n = len(adj)
    x, j = divmod(mark, 3)
    a, b, c = (rot[x][(j+t)%3] for t in range(3))
    h = adj[:] + [0]*4
    h[x] = 1 << a
    h[b] ^= 1 << x
    h[c] ^= 1 << x
    for u,v in [(x,n),(n,n+1),(n+1,n+2),(n+2,n+3),(n+3,x),(b,n),(c,n+3)]:
        assert not (h[u] >> v & 1 or h[v] >> u & 1)
        h[u] |= 1 << v
        h[v] |= 1 << u
    assert [i for i,row in enumerate(h) if row.bit_count()!=3] == [n+1,n+2]
    assert h[n+1].bit_count()==h[n+2].bit_count()==2
    return h

def run(seconds):
    db = sqlite3.connect("marks.sqlite")
    db.execute("""CREATE TABLE IF NOT EXISTS result
               (g INTEGER,m INTEGER,p INTEGER,q INTEGER,alpha INTEGER,
                PRIMARY KEY(g,m)) WITHOUT ROWID""")
    rows = [list(map(int,l.split())) for l in Path("catalog").read_text().splitlines()]
    order = [2187] + [i for i,r in enumerate(rows) if r[0]==24 and i!=2187]
    assert len(order)==2472 and sum(rows[i][73] for i in order)==156470
    start = time.monotonic()
    count = 0
    for i in order:
        rot,adj,marks = parse(rows[i])
        seen = {m for m, in db.execute("SELECT m FROM result WHERE g=?", (i,))}
        assert seen.issubset(marks)
        for m in marks:
            if m in seen: continue
            h = replace(rot,adj,m)
            try:
                opt,alpha,(w,e),cover = exact_lp(h)
            except ArithmeticError:
                db.commit()
                print("Unresolved LP at catalog index, mark:", i,m,flush=True)
                raise
            if 3*opt > 8:
                import networkx as nx
                cert = verify_positive(h,w)
                G = nx.Graph(cert["edges"])
                assert len(G)==28 and max(dict(G.degree()).values())==3
                assert not any(nx.triangles(G).values()) and nx.check_planarity(G)[0]
                print("VIOLATION",i,m,"chi_f",opt,cert,"upper-cover",cover,flush=True)
                db.commit()
                return
            db.execute("INSERT INTO result VALUES(?,?,?,?,?)",
                       (i,m,opt.numerator,opt.denominator,alpha))
            count += 1
            if time.monotonic()-start >= seconds: break
        db.commit()
        if time.monotonic()-start >= seconds: break
    hist = sorted((Fraction(p,q),k) for p,q,k in db.execute(
        "SELECT p,q,count(*) FROM result GROUP BY p,q"))
    print("New exact LPs:",count,"seconds:",round(time.monotonic()-start,1),
          "cumulative:",sum(k for f,k in hist),"/ 156470")
    print("Cumulative replacement optima:",[(str(f),k) for f,k in hist])
    print("Cumulative independence numbers:",list(db.execute(
        "SELECT alpha,count(*) FROM result GROUP BY alpha ORDER BY alpha")))
    if hist:
        f=hist[-1][0]
        print("First maximizers (catalog index, mark):",list(db.execute(
            "SELECT g,m FROM result WHERE p=? AND q=? ORDER BY g,m LIMIT 3",
            (f.numerator,f.denominator))))
    db.close()

if __name__=="__main__":
    run(float(sys.argv[1]))
'''
with (work / "replacements.py").open("x") as f:
    f.write(script)
subprocess.run([sys.executable, "replacements.py", "264"], cwd=work, check=True)
```
