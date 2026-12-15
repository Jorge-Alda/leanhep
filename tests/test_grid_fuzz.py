"""Regression tests for complex tolerance comparison in run_numerical_grid_fuzz."""

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

from leanhep.audit import run_numerical_grid_fuzz  # noqa: E402


class NumericalGridFuzzTests(unittest.TestCase):
    def test_signed_zero_and_machine_epsilon_noise_not_flagged_theta_dependent(self):
        # Produces tiny +/- 1e-16 real and imaginary residuals of opposite signs across angles.
        res = run_numerical_grid_fuzz(
            num_expr="1e-16 * (w - 1) - 1e-16 * (w.conjugate() - 1)",
            den_expr="1.0",
            max_cutoff_N=12,
        )
        self.assertFalse(res["theta_dependent_across_convergent_angles"])
        self.assertEqual(res["anomalies_detected"], [])
        for entry in res["angle_results"]:
            for val_str in entry["sample_values_at_largest_x"].values():
                self.assertEqual(val_str, "0.00000+0.00000j")

    def test_genuine_theta_dependence_still_detected(self):
        res = run_numerical_grid_fuzz(
            num_expr="w",
            den_expr="1.0",
            max_cutoff_N=6,
        )
        self.assertTrue(res["theta_dependent_across_convergent_angles"])
        self.assertEqual(res["anomalies_detected"], [])


if __name__ == "__main__":
    unittest.main()
