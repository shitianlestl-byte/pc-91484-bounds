# Mathematical research record

[The work log](../log.md) summarizes the discovery and verification in UTC. [tool-events.json](tool-events.json) contains selected command and output excerpts from the computational exploration. It includes eliminant tests, rejected sector cuts, boundary searches and numerical optimization. Each `source_created_utc` is the recorded creation time of the corresponding research script, not a measured start time for the process. The commands use relative names. Output excerpts omit machine-specific details. This is a privacy-filtered selection, not a full session export or a claim of compliance with a particular grading standard.

### Reproducing the exploratory calculations

The sources in [experiments](experiments/) are provided for context. Run the indicated commands there in a scratch copy. The polynomial-ring initialization in `general.py` has been inlined so it does not require an earlier checkout. Some scripts write JSON caches. The exploratory environment included Python 3.12, NumPy 2.3.5, python-flint 0.9.0, SciPy 1.17.0 and mpmath 1.3.0.

* `iy.py` and `general.py` explore real projections. Their projected real roots may lie outside the triangle.
* `full.py`, `complexes.py` and `cscan.py` explore the projective complex solutions with a numerical filter. The angle-spread cut used in these tests is discarded.
* `sector.py`, `border.py`, `reconstruct.py`, `sec2.py` and `cdf.py` study the normalized sector and its boundary.
* `bopt.py` and `borderopt.py` search numerically for useful bounds. An objective sentinel or an optimizer's output is not an exact bound.

As a separate reproduction aid, `python generate_centers.py` generates a candidate integer table in `candidate-centers.txt` in the current directory. It uses numerical refinement and is optional. The separately supplied [exact checker](../verify.py) reads [centers.txt](../centers.txt) directly. The analytic proof is independent of these scripts.

### Lean development

[formalization.json](formalization.json) lists the original research files in creation order with their filesystem creation and last-write times in UTC. Its paths are relative to the submission. The checks are the names as written in the source, inside their respective namespaces. The published sources use normalized line endings. The [compilation record](../check_output.txt) gives the full theorem names and verification results.
