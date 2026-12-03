```python
import base64, lzma, shutil, subprocess, tempfile, time
from pathlib import Path

# Reconstitute the standalone driver printed in run 4; no persistent files assumed.
blob = """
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
"""
src = lzma.decompress(base64.b64decode(blob)).decode()
assert "struct Driver" in src and "int solve(Pattern &p,int salt)" in src

def audit(B, kind, nv, ne, nt, *g):
    s = kind % 3
    d = len(g)
    M = (1 << 33) - 1
    def rotate(x, t):
        return ((x << t) & M) | (x >> (33-t))
    def nullwords(A, rows):
        piv = {}
        K = [0]
        for x in rows:
            while x&A:
                k = (x&A).bit_length()
                if k not in piv:
                    piv[k] = x
                    break
                x ^= piv[k]
            else:
                K += [v^x for v in K]
        return K
    assert d == B.bit_count()+s and nullwords(M,g) == [0]
    # Check order-three invariance by exact membership, without generating the code.
    piv = {}
    def reduce(x):
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        return x
    for v in g:
        x = reduce(v)
        assert x
        piv[x.bit_length()] = x
    assert all(not reduce(rotate(v,11)) for v in g)
    D = set()
    for t in range(33):
        K = nullwords(rotate(B,t),g)
        assert len(K) == len(set(K)) == 1<<s
        D.update(K)
    D.remove(0)
    A = {x:{y for y in D if x<y and (x^y) in D} for x in D}
    ntri = 0
    for x in D:
        for y in A[x]:
            T = A[x] & A[y]
            ntri += len(T)
            assert all(not (T & A[z]) for z in T)
    assert (len(D),sum(map(len,A.values())),ntri) == (nv,ne,nt)
    assert (s or not D) and (s != 1 or ne == 0)

start = time.monotonic()
counts = {16:1760659,17:1760659,18:1563922,19:1232609,20:860203,
          21:529630,22:286080,23:134523}
with tempfile.TemporaryDirectory(prefix="invariant33-") as tmp:
    path = Path(tmp)
    (path/"driver.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-DNDEBUG",
                    str(path/"driver.cpp"),"-o",str(path/"driver")],check=True)
    for b,N in counts.items():
        seconds = int(257 - (time.monotonic()-start))
        if seconds < 5:
            break
        res = subprocess.run([str(path/"driver"),str(b),"0",str(N+1),str(seconds),"33"],
                             capture_output=True,text=True,check=True,timeout=seconds+15)
        examples = []
        for line in res.stdout.splitlines():
            tag, *nums = line.split()
            nums = list(map(int,nums))
            if tag == "EX":
                audit(*nums)
                examples.append(nums)
            elif tag == "MISS":
                print("Unresolved mask:",nums[0],flush=True)
            elif tag == "RESULT":
                bb, skip, n, complete, *rest = nums
                assert (bb,skip)==(b,0) and sum(rest[:7])==n
                assert n<=N and (not complete or n==N)
                print("b,skip,processed,complete,cyclic[0:3],split[0:3],miss,digest:",
                      *nums,"seconds",round(time.monotonic()-start,1),flush=True)
            else:
                raise ValueError(tag)
        if examples:
            v = max(examples,key=lambda a:a[1])
            print("Audited certificate: B =",[j for j in range(33) if v[0]>>j&1],
                  "; Bmask,type,|D|,edges,triangles,generators =",v,flush=True)
        if not complete:
            print("Resume at b,skip =",b,n,flush=True)
            break
```
