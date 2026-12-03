```python
from pathlib import Path
from math import isqrt
import subprocess
import time

work = Path("/home/runner/work/_temp/w/ten_factor__knpej3a")
src = (work / "sieve.cpp").read_text()
old = "best=max(best,n);"
assert src.count(old) == 1
src = src.replace(old, r'''
        if(n>best){
            best=n;
            cout<<"BEST "<<K<<" "<<q<<" "<<low<<" "<<start<<" "<<n;
            for(int i=0;i<=H;i++) if(hit[H+start+i]) cout<<" "<<i;
            cout<<endl;
        }
''')
instrumented = work / "full_sieve.cpp"
instrumented.write_text(src)
exe = work / "full_sieve"
subprocess.run(["g++", "-std=c++17", "-O3", "-fsanitize=undefined",
                "-fno-sanitize-recover=undefined", str(instrumented),
                "-o", str(exe)], check=True)

for k, H, kap, last in [(14,69,2,73), (13,56,2,147),
                         (14,69,1,191), (13,56,1,454)]:
    started = time.monotonic()
    print(f"Starting k={k} H={H} kappa={kap} tags=0..{last}", flush=True)
    with subprocess.Popen([str(exe), str(k), str(kap), "0", str(last)],
                          stdout=subprocess.PIPE, text=True) as p:
        for line in p.stdout:
            print(line.rstrip(), flush=True)
            if line.startswith("BEST "):
                K, q, low, start, n, *indices = map(int, line.split()[1:])
                a = low**2 + start*q
                exact = [i for i in range(H+1)
                         if (v := a+i*q) >= 0 and isqrt(v)**2 == v]
                assert K == k and len(exact) == n and indices == exact
                print(f"  verified a={a} q={q} N={H+1} indices={exact}", flush=True)
        assert p.wait() == 0
    print("seconds", round(time.monotonic()-started, 2), flush=True)
```
