import math, sys
from fractions import Fraction
sys.path.insert(0, '.')
from sturm_sq import margin, L43
def cf(a):  # [0; a1, a2, ...]
    x = 0.0
    for t in reversed(a): x = 1/(t + x)
    return x
cases = {
 'sqrt(2)-0.7 ~0.714': math.sqrt(2)-0.7,
 '[0;1,2,2,2,..] ~0.707': cf([1]+[2]*40),
 '[0;1,3,1,3,..]': cf([1]+[3,1]*20),
 '[0;1,1,4,1,4..] ~0.8': cf([1,1]+[4,1]*20),
 '[0;1,8,1,1,1..] ~0.89': cf([1,8]+[1]*40),
 '[0;1,2,30,2,2..] (cociente 30)': cf([1,2,30]+[2]*30),
 '[0;1,2,2,2,40,2..] (cociente 40 tardío)': cf([1,2,2,2,40]+[2]*30),
 '[0;1,1,1,1,..] = 1/φ (ρ<log3 2)': cf([1]*40),
}
for name, rho in cases.items():
    res = [margin(rho, th, S=12000, P=4000) for th in (0.0, rho, 0.123, 0.5, 0.777, 0.31415)]
    Ms = [round(r[0]) for r in res]
    print(f"{name:42s} ρ={rho:.5f} 2.41c={L43*(rho*math.log2(3)-1):+.3f}  M por θ: {Ms}  (s,p) peor θ: {min(res)[1:]}", flush=True)
